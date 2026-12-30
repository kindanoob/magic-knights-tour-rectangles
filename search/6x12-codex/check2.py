"""Independent validation using the cycle of labels and squared distances."""
import sys
from pathlib import Path

def verify(board, h, w, closed=True):
    size = h*w
    if len(board) != h or any(len(row) != w for row in board):
        raise ValueError('shape')
    coords = sorted((label,x,y) for y,row in enumerate(board) for x,label in enumerate(row))
    if [v for v,x,y in coords] != list(range(1,size+1)):
        raise ValueError('labels')
    for (_,x,y),(v,a,b) in zip(coords,coords[1:]+coords[:int(closed)]):
        if (x-a)**2+(y-b)**2 != 5:
            raise ValueError(f'move to {v}')
    for line in [*board,*zip(*board)]:
        if sum(2*v-size-1 for v in line):
            raise ValueError('line sum')

if __name__ == '__main__':
    filename,h,w = sys.argv[1:4]
    lines = Path(filename).read_text().strip().split('\n\n')
    for block in lines:
        verify([list(map(int,r.split())) for r in block.splitlines()],int(h),int(w),'--open' not in sys.argv)
    print('OK',filename,len(lines))
