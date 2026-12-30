"""Check that all 512 jobs are there and belong to the complete lists, write results.txt with the numbers of each job,
and reconstruct the full set of tours from the two symmetry reductions."""
import sys
from pathlib import Path
from check2 import verify

def need(ok,text):
    if not ok:sys.exit(text)

jobs=Path('progress/jobs')
need((jobs/'input.txt').read_text().strip()=='512 parts, complete lists p0 p1 p2','these jobs do not belong to the complete lists')
need(sorted(x.name for x in jobs.glob('*.done'))==sorted(f'{i}.done' for i in range(512)),'jobs are missing')
table=[]
counts=[0]*5
boards=set()
for part in range(512):
    raw=Path(f'progress/jobs/{part}.done').read_text()
    header, data=raw.split('\n',1)
    numbers=list(map(int,header.split()))
    need(len(numbers)==5 and min(numbers)>=0,f'job {part} is damaged')
    table.append(' '.join(map(str,[part]+numbers)))
    counts=[x+y for x,y in zip(counts,numbers)]
    entries=data.strip().split('\n\n') if data.strip() else []
    need(len(entries)==numbers[-1],f'job {part} is damaged')
    for entry in entries:
        x=tuple(map(int,entry.split()))
        need(len(x)==72,f'job {part} is damaged')
        for seq in (x,x[::-1]):
            boards.add(seq)
            boards.add(tuple(seq[i] for r in range(5,-1,-1) for i in range(12*r,12*r+12)))
need(counts[0]==3576193 and len(boards)==4*counts[4],'wrong number of pairs or boards')
print('mask pairs, board pairs after column tests, after row tests, DFS nodes, representatives',counts)
print('total boards',len(boards))
lines=[]
for x in sorted(boards):
    b=[x[i:i+12] for i in range(0,72,12)]
    verify(b,6,12,False)
    r,c=divmod(x.index(1),12)
    u,v=divmod(x.index(72),12)
    if abs(r-u)*abs(c-v)==2:raise ValueError('closed example',b)
    lines.append('\n'.join(' '.join(map(str,row)) for row in b))
Path('progress/open-6x12-all.txt').write_text('\n\n'.join(lines)+'\n')
Path('results.txt').write_text('job pairs_of_number_sets pairs_of_ends pass_row_test search_steps tours\n'+'\n'.join(table)+'\n')
classes=set()
for x in boards:
    rev=tuple(73-k for k in x)
    up=tuple(x[i] for r in range(5,-1,-1) for i in range(12*r,12*r+12))
    orbit={x,up,x[::-1],up[::-1]}
    orbit.update(tuple(73-k for k in a) for a in list(orbit))
    need(len(orbit)==8 and orbit<=boards,'the images of a tour are missing')
    classes.add(min(orbit))
print('classes under reflections and reversal',len(classes))
