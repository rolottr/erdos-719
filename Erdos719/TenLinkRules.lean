module

public import Erdos719.Definitions

@[expose] public section

namespace Erdos719.TenLink

open Finset

abbrev Vert := Fin 10
abbrev Edge := Finset Vert
abbrev Graph := Finset Edge

abbrev Matching (M : Graph) := ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b

abbrev Needs (M : Graph) (X e : Edge) :=
  e ∉ M ∧ (∃ a ∈ M, ¬ Disjoint a e) ∧ Disjoint X e

def Charge (G : Graph) : Prop :=
  ∃ (M : Graph) (X : Edge), M ⊆ G ∧ M.Nonempty ∧ Matching M ∧ X.card ≤ M.card ∧
    ∀ e ∈ G, ¬ Needs M X e

abbrev Perm := Equiv.Perm Vert

def embeds (π : Perm) (K G : Graph) := ∀ e ∈ K, e.map π.toEmbedding ∈ G

def Excludes (G K : Graph) := ∀ π, ¬ embeds π K G

private theorem next_edge {G K M : Graph} {X : Edge} {π : Perm}
    (hu : ∀ e ∈ G, e.card = 2) (bad : ¬ Charge G) (emb : embeds π K G)
    (sub : M ⊆ K) (hn : M.Nonempty) (hm : Matching M) (hc : X.card ≤ M.card) :
    ∃ e ∈ (univ : Edge).powersetCard 2, e.map π.toEmbedding ∈ G ∧ Needs M X e := by
  classical
  by_contra! h
  let M' := M.image (map π.toEmbedding)
  apply bad
  refine ⟨M',X.map π.toEmbedding,?_,hn.image _,?_,?_,?_⟩
  · intro m hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    exact emb a (sub ha)
  · intro a ha b hb ne
    obtain ⟨a,ha0,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb0,rfl⟩ := mem_image.mp hb
    exact (disjoint_map _).mpr (hm a ha0 b hb0 (fun e ↦ ne (congrArg _ e)))
  · simpa only [M',card_map,card_image_of_injective _ (map_injective _)] using hc
  · rintro e he ⟨hnM,⟨a,ha,had⟩,hd⟩
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    let e' := e.map π.symm.toEmbedding
    have eq : e'.map π.toEmbedding = e := by ext; simp [e']
    have h2 : e' ∈ (univ : Edge).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (hu e he)⟩
    have nn := h e' h2 (eq.symm ▸ he)
    apply nn
    refine ⟨fun hm' ↦ hnM (eq ▸ mem_image_of_mem _ hm'),⟨a',ha',?_⟩,?_⟩
    · intro hd'
      exact had (eq ▸ (disjoint_map π.toEmbedding).mpr hd')
    · exact (disjoint_map π.toEmbedding).mp (eq.symm ▸ hd)

abbrev Ready (K M : Graph) (X : Edge) :=
  M ⊆ K ∧ M.Nonempty ∧ Matching M ∧ X.card ≤ M.card ∧ ∀ e ∈ K, ¬ Needs M X e

theorem leaf {G K M : Graph} {X : Edge}
    (hu : ∀ e ∈ G, e.card = 2) (hs : G.card ≤ 7) (bad : ¬ Charge G)
    (full : K.card = 7) (ready : Ready K M X) : Excludes G K := by
  intro π hem
  obtain ⟨e,_,hG,hn⟩ := next_edge hu bad hem ready.1 ready.2.1 ready.2.2.1 ready.2.2.2.1
  have he : e ∉ K := fun h ↦ ready.2.2.2.2 e h hn
  have hsub : (insert e K).image (map π.toEmbedding) ⊆ G := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    rcases mem_insert.mp ha with rfl | h
    · exact hG
    · exact hem a h
  have := card_le_card hsub
  rw [card_image_of_injective _ (map_injective _),card_insert_of_notMem he,full] at this
  omega

def renum (e : Edge) (n : Vert) : Perm :=
  let v := if h : e.Nonempty then e.max' h else 0
  if n < v then Equiv.swap n v else Equiv.refl _

abbrev Branches (K M : Graph) (X : Edge) (n : Vert) (next : List Edge) :=
  ∀ e ∈ (univ : Edge).powersetCard 2, Needs M X e →
    (e.map (renum e n).toEmbedding ∈ next ∧
      ∀ a ∈ K, a.map (renum e n).symm.toEmbedding ∈ K)

theorem step {G K M : Graph} {X : Edge} {n : Vert} {next : List Edge}
    (hu : ∀ e ∈ G, e.card = 2) (bad : ¬ Charge G)
    (ready : Ready K M X) (br : Branches K M X n next)
    (ih : ∀ a ∈ next, Excludes G (insert a K)) : Excludes G K := by
  intro π hem
  obtain ⟨e,h2,hG,hn⟩ := next_edge hu bad hem ready.1 ready.2.1 ready.2.2.1 ready.2.2.2.1
  let τ := renum e n
  obtain ⟨hmem,hfix⟩ := br e h2 hn
  apply ih _ hmem (τ.symm.trans π)
  intro a ha
  rcases mem_insert.mp ha with rfl | h
  · have eq : (e.map τ.toEmbedding).map (τ.symm.trans π).toEmbedding = e.map π.toEmbedding := by
      ext x; simp only [mem_map_equiv,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
    rwa [eq]
  · have hh := hem _ (hfix a h)
    rw [map_map] at hh
    exact hh

end Erdos719.TenLink
