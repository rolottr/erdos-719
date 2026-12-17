import json,subprocess
from pathlib import Path
for n in range(7,13):
    d=json.loads(Path(f'design{n}.json').read_text())
    data=' '.join(str(sum(1<<i for i in b)) for b in d)
    s=subprocess.check_output(['./anneal',str(n)],text=True,input=data)
    print(s,end='',flush=True)
    if int(s.splitlines()[0].split()[3])<0: break
