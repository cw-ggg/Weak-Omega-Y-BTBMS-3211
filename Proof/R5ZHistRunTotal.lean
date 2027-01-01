import R5ZHistRunRecover
/-! 可办理性的局部充分条件。不需要给定增长清单、投影成品、试放树或办理成功式。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {A P R : Stack} {b : Column} {D G V : Forest} {s : List Key} {t : Patch} {U : List Patch} {K : Menu}

def replaceable (x : ℕ) (D : Forest) (P : Stack) :=
  ∃ W, D.cols = P ++ (shift (x+1) P.length W).cols

/-- 能缩回实际选中的余段。两种可能的删除点只检查相应真实余串的号。 -/
structure CanRead (A : Stack) (b : Column) (s : List Key) (D : Forest) : Prop where
  adjacent : Matched A.length b s D → ∃ P R V, Draw A.length b s D P R V
  ordinary : ∀ P R V, Draw A.length b s D P R V → Weak A.length (receive A b s).length V
  lowered : ∀ P R V, Draw A.length b s D P R V → ∀ G, Closes (A ++ [b]) (project A.length V) G →
    forest P < G → ∃ g : Protect.Port, g.x = A.length ∧ g.s = s ∧ Protect.Protected g (A ++ [b]) G (forest P)
  suffix : ∀ P R V, Draw A.length b s D P R V → ∀ G, Closes (A ++ [b]) (project A.length V) G →
    forest P < G → ∀ trial, Introduce A b s G trial →
    replaceable A.length D ((Patch.mk s D P R V G trial Tree.empty).cut A.length b)

theorem can_tick (h : Host A b) (o : Current A b D) (read : CanRead A b s D)
    (key : Noninc s ∧ two < s ∧ Early A.length s) : ∃ u, Tick A b D s u := by
  by_cases hit : Matched A.length b s D
  · obtain ⟨P,R,V,d⟩ := read.adjacent hit
    have v := d.formed o.fit.1
    obtain ⟨G,cl,_⟩ := projection_unique (A ++ [b]) A.length v
    rcases le_or_gt G (forest P) with l|l
    · exact ⟨_,.flat d cl l⟩
    have weak := read.ordinary _ _ _ d
    have u := d.seal_projection h.sound key.2.2 key.1 key.2.1 o.closed o.fit.1 weak cl
    have f := d.fit o.fit
    rw [show (receive A b s).length = (A ++ [b]).length+1 by simp [receive]] at weak
    rw [show A.length+1=(A ++ [b]).length by simp] at f
    have good := fit_project (by simp) v weak f cl u
    obtain ⟨Y,i,_⟩ := introduce_unique A b s good.1
    obtain ⟨W,t⟩ := read.suffix _ _ _ d _ cl l Y i
    exact ⟨some ⟨s,D,P,R,V,G,Y,W⟩,.grow rfl rfl ⟨d,cl,l,read.lowered _ _ _ d _ cl l,i,t⟩⟩
  exact ⟨_,.skip hit⟩

theorem deterministic {u v : Option Patch} (h : Host A b) (o : Current A b D) (read : CanRead A b s D)
    (k : Tick A b D s u) (j : Tick A b D s v) : u = v := by
  refine k.unique j ?_
  rintro t rfl
  obtain ⟨rfl,rfl,w⟩ := tick_write k
  exact w.fit o.fit h.sound o.closed (read.ordinary _ _ _ w.read)

/-- 每次增长只检查读入冠和后继可继续办理的条件。I 可以依赖尚未处理的候选。 -/
structure Domain (A : Stack) (b : Column) (I : Menu → Forest → Prop) : Prop where
  ok : ∀ s K D, I (s::K) D → Current A b D → CanRead A b s D
  skip : ∀ s K D, I (s::K) D → Current A b D → Tick A b D s none → I K D
  grow : ∀ t K, I (t.fee::K) t.before → Current A b t.before → Write A b t →
    Check A b t ∧ I K (t.result A.length)

theorem executes {I : Menu → Forest → Prop} (domain : Domain A b I) (h : Host A b)
    (o : Current A b D) (entry : I K D) (key : ∀ s ∈ K, Noninc s ∧ two < s ∧ Early A.length s) :
    ∃ U, exec A b K D = some U ∧ ∀ t ∈ U, Check A b t := by
  induction K generalizing D with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons s K ih =>
    have step := can_tick h o (domain.ok _ _ _ entry o) (key _ List.mem_cons_self)
    have rest := fun v m => key v (List.mem_cons_of_mem s (l := K) m)
    have some : ∃ u, attempt A b D s = Option.some u := by rw [attempt,dif_pos step];exact ⟨_,rfl⟩
    obtain ⟨u,r⟩ := some
    have k := attempted r
    cases u with
    | none =>
      obtain ⟨U,f,q⟩ := ih o (domain.skip _ _ _ entry o k) rest
      exact ⟨_,by simpa [exec_step,r] using f,q⟩
    | some t =>
      obtain ⟨rfl,rfl,w⟩ := tick_write k
      obtain ⟨q,next⟩ := domain.grow t K entry o w
      obtain ⟨T,f,chk⟩ := ih (w.step h o q).2.1 next rest
      exact ⟨t::T,by simp [exec_step,r,f],by simpa using And.intro q chk⟩

theorem total {I : Menu → Forest → Prop} (h : Start A b D) (domain : Domain A b I)
    (entry : I (menu A.length D) D) : ∃ U, execute A b D = some U ∧ Finished A b D U := by
  have key : ∀ s ∈ menu A.length D, Noninc s ∧ two < s ∧ Early A.length s := by
    unfold menu;split
    · exact fun _ m => candidate_ok m
    simp
  obtain ⟨U,e,k⟩ := executes domain h.host h.entry entry key
  exact ⟨_,e,complete h e k⟩

end R5Z.HistRun
