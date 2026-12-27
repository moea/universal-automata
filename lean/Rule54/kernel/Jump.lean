import Rule54Lean.BulkCases

/-! The five premises of a composite jump are the overlapping subcomputations of HashLife.jump_join. Repeated trees and proofs can be shared. -/
namespace Replay
open Rule54 Rule54.HashLife
inductive Tree where
 | leaf : Nat → Tree
 | fork : Tree → Tree → Tree
open Tree
def read : (k : Nat) → Tree → Word Nibble k
  | 0, leaf n => BitVec.ofNat 4 n
  | 0, fork _ _ => (0 : Nibble)
  | k+1, fork a b => (read k a, read k b)
  | k+1, t => (read k t, read k t)
def J (k : Nat) (a b c : Tree) : Prop := jump H k (read (k+1) a, read (k+1) b) = read (k+1) c
theorem combine (k : Nat) (a b c d x y z u v : Tree)
    (p : J k a b x) (q : J k b c y) (r : J k c d z) (s : J k x y u) (t : J k y z v) :
    J (k+1) (fork a b) (fork c d) (fork u v) :=
  jump_join (k:=k) (a:=read (k+1) a) (b:=read (k+1) b)
    (c:=read (k+1) c) (d:=read (k+1) d) (x:=read (k+1) x)
    (y:=read (k+1) y) (z:=read (k+1) z) (u:=read (k+1) u) (v:=read (k+1) v) p q r s t
theorem basic (a b c d u v : Nat) (p : (H (BitVec.ofNat 4 a) (BitVec.ofNat 4 b) (BitVec.ofNat 4 c)).toNat = u)
    (q : (H (BitVec.ofNat 4 b) (BitVec.ofNat 4 c) (BitVec.ofNat 4 d)).toNat = v) :
    J 0 (fork (leaf a) (leaf b)) (fork (leaf c) (leaf d)) (fork (leaf u) (leaf v)) := by
  subst u; subst v
  unfold J; simp [read, jump]
end Replay
