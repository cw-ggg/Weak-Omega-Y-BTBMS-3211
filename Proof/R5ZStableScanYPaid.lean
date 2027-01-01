import R5ZStableScanYCall
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 15000
namespace R5ZStableScanY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)

def paid : Y := [4,10,15]
def paidTree : YTree := .mk (.odd 0 [(0,.mk [.mk .dual empty] [1,1])] []) empty

theorem paid_rows : symbol (fullHead paid) 4 = copyRow 3 ∧ symbol (fullHead paid) 5 = [] := by
  obtain ⟨s,e,k,_⟩ := checked true
  have y : fullHead paid = s.val := e.symm
  rw [y,symbol_eq,symbol_eq,Forest.Relative.Cert.record k 4 (by decide +kernel),
    Forest.Relative.Cert.record k 5 (by decide +kernel)]
  decide +kernel

theorem paid_cuts : full (fullHead paid) 3 = false ∧
    copies (fullHead paid) (copyRow 3) 5 4 = ([(4,5)],5) := by
  obtain ⟨k,b⟩ := paid_rows
  constructor
  · rw [full,k,b];decide +kernel
  change (if symbol (fullHead paid) 4 = copyRow 3 then
    let p := copies (fullHead paid) (copyRow 3) 4 5
    ((4,5)::p.1,p.2) else ([],4)) = _
  rw [if_pos k]
  have l : copies (fullHead paid) (copyRow 3) 4 5 = ([],5) := by
    change (if symbol (fullHead paid) 5 = copyRow 3 then
      let p := copies (fullHead paid) (copyRow 3) 3 (ystop (fullHead paid) 5)
      ((5,ystop (fullHead paid) 5)::p.1,p.2) else ([],5)) = _
    rw [b,if_neg (by decide : ([] : Symbol) ≠ copyRow 3)]
  rw [l]

theorem paid_run : amount (fullHead paid) 3 = some (1,2) ∧ read paid = some [paidTree] := by
  obtain ⟨n,k⟩ := paid_cuts
  have z : outerStop (fullHead paid) 3 = 5 := by
    rw [outerStop,if_neg (by decide +kernel),if_neg (by simp [n])]
    exact congrArg Prod.snd k
  have s : segments (fullHead paid) 3 = [(4,5)] := congrArg Prod.fst k
  have q : amount (fullHead paid) 3 = some (1,2) := by
    rw [amount,simple,n,z,s];decide +kernel
  have v : visibleRoots paid = [3] := by
    obtain ⟨_,_,_,_,h,_,_⟩ := first_layer paid_head.1 paid_head.2
    change ([3].filter (fun x => !(omitRoot paid x))).head? = _ at h
    rw [visibleRoots,show roots paid = [3] from rfl,List.filter_cons]
    rw [List.filter_cons] at h
    split at h <;> simp_all only [ite_true,List.filter_nil,List.head?_nil,reduceCtorEq]
  refine ⟨q,?_⟩
  have l : lower (fullHead paid) 3 = some empty := by rw [lower,z,if_pos (by rfl)]
  rw [read,v,List.mapM_cons,child,q]
  simp only [Option.bind_eq_bind,Option.bind_some,l];rfl

theorem paid_actual : ∃ s : Expr, s.val = fullHead paid ∧ Local (code s) 2 ∧
    ranked s 3 = [payment (1,2)] ∧ unbillAll (light 2) = [Blank] ∧ Correct s 3 paidTree := by
  obtain ⟨s,e,a,l,v,h,k,_,r⟩ := first (w:=paid) paid_head.1 paid_head.2
  have y := r _ (List.mem_of_mem_head? h)
  have t := amount_spec a y.root v (u:=(1,2)) (by rw [e];exact paid_run.1)
  refine ⟨s,e,l,t.1,?_,?_⟩
  · rw [t.2.2 (by decide),e,show segments (fullHead paid) 3 = [(4,5)] from congrArg Prod.fst paid_cuts.2];rfl
  apply child_correct a v y
  have b := paid_run.2
  rw [read] at b
  obtain ⟨xs,q⟩ := List.head?_eq_some_iff.mp h
  rw [q,List.mapM_cons] at b
  simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq,List.cons.injEq] at b
  obtain ⟨_,w,_,_,rfl,_⟩ := b
  rw [e];exact w
end R5ZStableScanY
