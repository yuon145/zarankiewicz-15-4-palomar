module
public import Dataterminal10s0
public import Dataterminal10s1
public import Dataterminal10s2
@[expose] public section

namespace EightB
def terminal10 : List (List Nat) := [terminal10s0,terminal10s1,terminal10s2].flatten
end EightB
