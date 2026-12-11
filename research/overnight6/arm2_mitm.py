# BFS from A2 and from targets {c,9c-1}; moves D,H,O,P label-preserving graph
def neigh(x):
    yield 'D',2*x
    if x%2==0: yield 'H',x//2
    else: yield 'O',(3*x+1)//2
    if x%3==2: yield 'P',(2*x-1)//3
def bfs(starts,depth,cap):
    seen=dict(starts); frontier=list(starts)
    for d in range(depth):
        nxt=[]
        for x in frontier:
            for mv,y in neigh(x):
                if y<=cap and y not in seen:
                    seen[y]=seen[x]+mv; nxt.append(y)
        frontier=nxt
        print(" depth",d+1,"seen",len(seen),"frontier",len(frontier),flush=True)
    return seen
j=17587; A2=4526+6561*j; c=81044074
print("A2 side")
fwd=bfs({A2:""},34,10**14)
print("target side")
bwd=bfs({c:"G",9*c-1:"g"},34,10**14)
common=set(fwd)&set(bwd)
print("common",len(common))
best=sorted(common,key=lambda x:len(fwd[x])+len(bwd[x]))[:10]
for x in best: print(x,fwd[x],"|",bwd[x],len(fwd[x])+len(bwd[x]))
