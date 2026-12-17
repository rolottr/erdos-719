from pathlib import Path
print('n t shapes cxx_nodes greedy_calls exact_cover_nodes python_nodes')
for n,counts in [(8,[1,2,4,6]),(10,[1,2,5,14,32,90,209])]:
    for t,count in enumerate(counts,1):
        base=f'{n}_{t}'
        shapes=Path(f'p{base}.txt').read_text().splitlines()
        assert len(shapes)==count
        out=[n,t,count]
        for file in [f'p{base}.log',f'r{base}']:
            rows=Path(file).read_text().splitlines()
            assert len(rows)==count
            for j,line in enumerate(rows,1):
                vals=list(map(int,line.split()))
                assert vals[:3]==[n,t,j]
            out+=vals[3:]
        print(*out)
