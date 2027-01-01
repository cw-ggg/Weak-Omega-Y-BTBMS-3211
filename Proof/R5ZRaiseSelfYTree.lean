import R5ZRaiseSelfYWalk

/-! 同一下标层在两套等长表中的反读，逐树保留普通扫描。 -/
set_option maxHeartbeats 2300000
namespace R5ZRaiseSelfY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY
open R5Z.Cantor.Codec (words words_ok)
open R5Z.Letter (Word Blocks Pieces)
open R5Z.Letter.SupportY (owner)
open R5ZRenameY (Walk)
variable {R : Word → Word → Prop} {h k x y w z : Word} {ds es : Blocks} {b c : Books}

theorem node_walk (a : RealHead h) (r : RealHead k) (p : Walk R [1,2] h k)
    (l : List.Forall₂ (Walk R [1,2]) ds es) (d : Pieces ds) (e : Pieces es)
    (i : Point x) (j : Point y) (g : Across R (words.read x).term (words.read y).term) :
    Walk R [1,2] (h ++ raw ds x) (k ++ raw es y) := by
  obtain ⟨u,rfl,m⟩ := a.2
  obtain ⟨v,rfl,_⟩ := r.2
  have own : owner (anchor ++ u) (leading 4 ds) = some 4 := by
    rw [bypass m (R5ZRaiseGridY.lead_range 4 ds).2]
    cases ds <;> rfl
  have rest : Walk R (anchor ++ u) (raw ds x) (raw es y) := by
    have t := packet_walk l d e i j g le_rfl own (u:=[]) (by simp [Stop]) (.done _)
    rw [List.append_nil,List.append_nil] at t;exact t
  have s := (raw_ok d i).2.1
  have t := (raw_ok e j).2.1
  have a := segment (tail_walk p) m (by decide) (k:=0) (q:=anchor)
    (by intro i _ b h;simpa) s t (by simpa using rest)
  refine .keep (m:=2) rfl (by decide) ?_
  simpa [anchor] using a

structure Corresponds (R : Word → Word → Prop) (b c : Books) : Prop where
  tables : Named.Replacement Y Y b c
  low : List.Forall₂ R b.old c.old
  high : List.Forall₂ (Walk R [1,2]) b.high c.high

theorem parallel_cell (p : List.Forall₂ R ds es) {n : ℕ} (l : ds[n]? = some x) (r : es[n]? = some y) :
    R x y := by
  obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp l
  obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp r
  exact (List.forall₂_iff_get.mp p).2 n a b

theorem tail_assignment {u : ChargeLabel.Layer} (a : Named.Assigned words b (.tail x) u) :
    ∃ t, Table.compress b.old (words.read x) = some t ∧ u = .low (Cantor.parts t.term) := by
  cases a with | tail h => exact ⟨_,h,rfl⟩

theorem Corresponds.graph (a : Corresponds R b c) {s t : Tree} {u : ChargeLabel.Layer}
    (p : Graph ds x s) (q : Graph es y t) (l : Named.Assigned words b s u) (r : Named.Assigned words c t u) :
    List.Forall₂ (Walk R [1,2]) ds es ∧ Across R (words.read x).term (words.read y).term := by
  induction p generalizing es y t u with
  | @tail x i =>
    obtain ⟨v,h,rfl⟩ := tail_assignment l
    cases q with
    | node => cases r
    | tail j =>
      obtain ⟨z,k,g⟩ := tail_assignment r
      have e : v.term = z.term := by
        rw [←(Table.compressed a.tables.old (R5ZRenameY.normal i) h).1.rebuild,Charge.Layer.low.inj g,
          (Table.compressed a.tables.newOld (R5ZRenameY.normal j) k).1.rebuild]
      have d := Across.change h;rw [e] at d
      refine ⟨.nil,(d.compose (Across.change k).reverse).sub ?_⟩
      rintro _ _ ⟨_,m,n⟩
      exact parallel_cell a.low ((Table.lookup a.tables.old.order).mp m) ((Table.lookup a.tables.newOld.order).mp n)
  | @node h xs v s ds x t i f _ ih jh =>
    cases l with
    | node m g d =>
      cases q with
      | tail => cases r
      | node j k rest =>
        cases r with
        | node n u z =>
          have head := parallel_cell a.high ((Table.lookup a.tables.high).mp m) ((Table.lookup a.tables.newHigh).mp n)
          obtain ⟨b,p⟩ := ih k g u
          obtain ⟨c,w⟩ := jh rest d z
          exact ⟨.cons (node_walk i j head b f.data.1 k.data.1 f.data.2.1 k.data.2.1 p) c,w⟩

end R5ZRaiseSelfY
