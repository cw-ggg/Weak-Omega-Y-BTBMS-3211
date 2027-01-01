import R5ZHistRunFit
/-! 原件只查一次入口，接下来每个通过的增长支只在读入端核验。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x : ℕ} {A P R : Stack} {a b c : Column} {D H G V E : Forest} {s : List Key} {t : Patch} {r : ColAddr}

structure Host (A : Stack) (b : Column) : Prop where
  sound : Sound (A ++ [b])
  sorted : Noninc (tokens (priceRow A.length b))
  active : Public (A ++ [b]) A.length
  inner : Slots A b

theorem Host.ear (h : Host A b) : Earlier A.length b := by
  have k := h.sound A.length (by simp)
  rw [read_prefix (List.prefix_refl _)] at k;exact k

structure Current (A : Stack) (b : Column) (D : Forest) : Prop where
  fit : Fit (A.length+1) D
  closed : Sealed (A ++ [b]) D
  cap : ActualCap A.length b D

/-- 只在收到的相邻坐标 V 上核对弱尾与直接孩子的上限。 -/
structure Check (A : Stack) (b : Column) (t : Patch) : Prop where
  weak : Weak A.length (receive A b t.fee).length t.read
  top : ActualCap (A.length+1) (headColumn A.length (A.length+1) b t.fee) t.read
  equal : Receipt (A.length+1) (headColumn A.length (A.length+1) b t.fee) t.read

theorem Write.step (k : Write A b t) (h : Host A b) (o : Current A b t.before) (c : Check A b t) :
    Pull A b t.fee t.before (t.result A.length) ∧ Current A b (t.result A.length) ∧ Fit (A.length+1) t.new := by
  have f := k.fit o.fit h.sound o.closed c.weak
  have p := k.pull h.ear h.sorted o.fit.1 o.fit.2 f.2
  have r := k.read.fit o.fit
  have cap := receive_cap o.cap p.before p.gate p.early p.noninc r.2 c.top c.equal
  have up := projected_cap h.active h.inner h.ear r.1 k.close cap
  refine ⟨p,⟨k.fit_result o.fit f,k.seal h.sound o.closed o.fit.1 c.weak,?_⟩,f⟩
  intro i m a y
  rw [Patch.result,Tree.cols,List.head?_append_of_ne_nil _ k.present] at y
  exact up i m a y

theorem native_fit (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b) :
    Fit (A.length+1) (Phys.body E r) := by
  refine ⟨Protect.native_body_formed (std_inL std).2.1 _,?_⟩
  rw [show A.length+1=(A ++ [b]).length by simp]
  intro P c G v
  obtain ⟨y,u,g,_⟩ := actual_place st get (List.prefix_refl _) v
  have m := u.sound (std_inL std).1 g (A ++ [b] ++ P).length (by simp)
  have n := native_order std y
  rw [← u.equation g,List.length_append] at n
  rw [read_prefix (List.prefix_refl _),List.length_append] at m
  exact ⟨m,n⟩

theorem native_start (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E r))
    (se : Sealed A (forest (b::(Phys.body E r).cols))) : Host A b ∧ Current A b (Phys.body E r) := by
  have h := native_order std r
  rw [← st.equation get] at h
  obtain ⟨s,_,u⟩ := seal_cons.mp se
  rw [unpack] at u
  exact ⟨⟨st.sound (std_inL std).1 get,h,active,s⟩,native_fit std st get,u,cap⟩

end R5Z.HistRun
