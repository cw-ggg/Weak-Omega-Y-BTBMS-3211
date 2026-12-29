import R5TriHorizPrepare

namespace R5TriHoriz
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {X Z : Diagram} {r s : Line} {q p v n Q P A : ℕ} {k : Block}

/-- Zero uses `[3]`, positive uses `[2]`. -/
def block (Z : Diagram) (n : ℕ) : Block := ⟨Z, if n = 0 then 1 else 0⟩

/-- Two old edges are followed by the new B, then by the new image of P.
The statement about the pivot of a thick row applies to any earlier A. -/
structure Growth (k : Block) (A Q P n : ℕ) : Prop where
  valid : AtBlock k
  first : k.A = Q
  pivot : k.P = P
  fixed : k.φ A = A
  edge₁ : Qedge (out k) A Q
  edge₂ : Qedge (out k) Q P
  edge₃ : Qedge (out k) P (k.φ Q)
  edge₄ : Qedge (out k) (k.φ Q) (k.φ P)
  inside : inner (out k) A (k.φ Q) = [Q,P]
  widthQ : width k Q = 2
  widthP : width k P = 0
  space : k.φ Q + (n-1) < k.φ P
  fan : 0 < n → Strip (out k) Q P (k.φ Q) (n-1)
  calm : (line (out k) (k.φ Q)).count ≤ 2 ∨
    (line (out k) (k.φ Q)).pivot = (k.row P).pivot ∧ (k.row P).pivot < Q ∧ 2 < (k.row P).count

/-- The two branches have different physical images of Q. -/
theorem Control.zero (c : Control X Z Q P 0) (e : Qedge X Q P)
    (calm : (line X P).count ≤ 2 ∨ (line X P).pivot < Q) :
    let k := block Z 0
    AtBlock k ∧ k.A = Q ∧ k.P = P ∧ k.φ Q = Z.length ∧
      Qedge (out k) P (k.φ Q) ∧
      ((line (out k) (k.φ Q)).count ≤ 2 ∨
      (line (out k) (k.φ Q)).pivot = (k.row P).pivot ∧ (k.row P).pivot < Q ∧ 2 < (k.row P).count) := by
  let k := block Z 0
  let k₁ : Block := ⟨Z,0⟩
  have pre := c.prior.trans (List.dropLast_prefix _)
  have run : ThreeRun Z Q P := ⟨c.std,c.active_zero,e.lift pre⟩
  have h₁ : AtBlock k₁ := run.atBlock 0
  have h : AtBlock k := run.atBlock 1
  have a : k.A = Q := by change (active Z).minPt = _; rw [c.active_zero]; rfl
  have eq : k.φ Q = k₁.φ P := run.before 1
  have edge : Qedge (out k) P (k.φ Q) := by
    rw [eq]; exact run.run (i:=0) (m:=2) (by decide)
  refine ⟨h,a,run.pivot,eq.trans run.first,edge,?_⟩
  have l : k₁.P ≤ P := run.pivot.le
  have u : P < k₁.X.length := run.pivot ▸ h₁.src_room
  have pr : out k₁ <+: out k := Exact.prior h
  have rp : k₁.row P = line X P := lineInitial pre e.bound (by have := e.lt; omega)
  rw [eq,lineInitial pr (h₁.in_φ l u) (h₁.pos_φ l)]
  rw [←rp] at calm
  rcases le_or_gt (k₁.row P).count 2 with t|thick
  · exact .inl (Exact.forward_thin h₁ l u t)
  have t := calm.resolve_left thick.not_ge
  exact .inr ⟨(Exact.forward_pivot h₁ l u).trans (h₁.old _ (t.trans_eq a.symm)),t,thick⟩

theorem Control.positive (c : Control X Z Q P n) (e : Qedge X Q P) (pos : 0 < n) :
    let k := block Z n
    AtBlock k ∧ k.A = Q ∧ k.P = P ∧ k.φ Q = X.length+1 ∧ k.φ P = Z.length ∧
      Qedge (out k) P (k.φ Q) ∧ Strip (out k) Q P (k.φ Q) (n-1) := by
  have act := c.active_pos pos
  let k : Block := ⟨Z,0⟩
  have bk : block Z n = k := by simp [block,pos.ne',k]
  have d : k.P = P := by change (active Z).pivot = _; rw [act]; rfl
  have a : k.A = Q := by change (active Z).minPt = _; rw [act]; rfl
  have h : AtBlock k := AtBlock.first c.std (by rw [show (active Z).pivot = P from d]; have := e.lt; omega)
  have cell : Cell (active Z) Q P (X.length+1) := by
    rw [act]; exact ⟨0,Nat.lt_succ_self 1,rfl,rfl,rfl⟩
  have qval : k.φ Q = X.length+1 := by
    rw [h.middle a.le (e.lt.trans_eq d.symm) (by rw [←a]; exact h.ctrl.minMem)]
    exact cell.mate h.ctrl
  have pv : k.φ P = Z.length := by rw [←d]; exact h.startSite
  have len := c.size
  have pre : Strip Z.dropLast Q P (X.length+1) (n-1) :=
    (c.fan.shorten (Nat.sub_le _ _)).trim (List.dropLast_prefix _) (by omega)
      (by rw [List.length_dropLast]; omega)
  have f := pre.lift h.retained (by omega) (by rw [List.length_dropLast]; omega)
  have bound := h.retained.length_le
  change Z.dropLast.length ≤ _ at bound
  rw [List.length_dropLast] at bound
  rw [bk]
  refine ⟨h,a,d,qval,pv,?_,by rw [qval]; exact f⟩
  rw [qval]
  exact ⟨by have := e.bound; omega,by omega,by rw [f.base]; rfl⟩

theorem Control.growth (c : Control X Z Q P n) (d : Qedge X A Q) (e : Qedge X Q P)
    (calm : (line X P).count ≤ 2 ∨ (line X P).pivot < Q) : Growth (block Z n) A Q P n := by
  let k := block Z n
  have common : AtBlock k ∧ k.A = Q ∧ k.P = P ∧ Qedge (out k) P (k.φ Q) ∧
      (0 < n → Strip (out k) Q P (k.φ Q) (n-1)) ∧
      (0 < n → k.φ Q + (n-1) < k.φ P) ∧
      ((line (out k) (k.φ Q)).count ≤ 2 ∨
      (line (out k) (k.φ Q)).pivot = (k.row P).pivot ∧ (k.row P).pivot < Q ∧ 2 < (k.row P).count) := by
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · obtain ⟨h,a,b,_,g,t⟩ := c.zero e calm
      exact ⟨h,a,b,g,by omega,by omega,t⟩
    obtain ⟨h,a,b,v,w,g,f⟩ := c.positive e pos
    refine ⟨h,a,b,g,fun _ => f,?_,.inl ?_⟩
    · intro _
      change (block Z n).φ Q + _ < (block Z n).φ P
      rw [v,w,c.size]; omega
    change (line (out (block Z n)) ((block Z n).φ Q)).count ≤ 2
    rw [f.base]; exact Nat.le_refl 2
  obtain ⟨h,a,b,g,f,space,t⟩ := common
  have pre : X <+: out k := c.prior.trans h.retained
  have z : X <+: k.X := c.prior.trans (List.dropLast_prefix _)
  have fx : k.φ A = A := h.old _ (d.lt.trans_eq a.symm)
  have i : inner (out k) A (k.φ Q) = [Q,P] :=
    (((Road.last (d.lift pre)).more (e.lift pre)).more g).inside_eq le_rfl
  have w : width k Q = 2 := by rw [Exact.width_eq (d.lift z),fx,i]; rfl
  have u : P < k.X.length := b ▸ h.src_room
  have p : (k.row P).father = Q := (e.lift z).father
  have wp := Exact.old_width h b.le u (by rw [p,b]; exact e.lt)
  have ep := (Exact.same_iff h b.le u).mp wp
  rw [p] at ep
  refine ⟨h,a,b,fx,d.lift pre,e.lift pre,g,ep,i,w,wp,?_,f,t⟩
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · exact ep.lt
  exact space pos

theorem horizontal (t : OK X r) (seek : Seek X r s) (pos : 0 < v) (e : s.pivot = v)
    (a : Strip X q p v n) (b : v+n ≤ X.length)
    (eq : Shift.move X s q = Q) (ep : Shift.move X s p = P)
    (aq : Qedge X A Q) (qp : Qedge X Q P)
    (calm : (line X P).count ≤ 2 ∨ (line X P).pivot < Q) :
    ∃ Z, Control X Z Q P n ∧ Growth (block Z n) A Q P n ∧
      Path (X++[r]) (out (block Z n)) := by
  obtain ⟨Z,w,c⟩ := prepare t seek pos e a b eq ep
  have g := c.growth aq qp calm
  exact ⟨Z,c,g,w.trans g.valid.reaches⟩

#print axioms Control.zero
#print axioms Control.positive
#print axioms Control.growth
#print axioms horizontal
end R5TriHoriz
