import R5ZRaisedBTAlign

/-! 装回函数给出的实际改写满足对齐关系。 -/
set_option maxHeartbeats 1800000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun

variable {R : Layer → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n : ℕ}
  {cs ds : List Column} {vs : List Forest} {c : Column} {z : Back}


theorem written (b : Safe true s n cs) : Written R s n cs := by
  induction b with
  | nil =>
    intro t f _ z _ _ vs w
    cases w;exact ⟨[],.nil,fun _ => rfl⟩
  | @keep s n c cs g l _ _ ir it =>
    rintro t f a z rfl i vs w
    rw [read_cons,g] at w ⊢
    obtain ⟨xs,ys,rfl,x,y⟩ := split w
    obtain ⟨es,rfl,m,u,k,v⟩ := wrote_row a rfl i l ir x
    obtain ⟨ds,w,e⟩ := it (a.push _) (by simp) i.push y
    have off : port (src es) = none := by
      cases h : port (src es) with
      | none => rfl
      | some p => rw [port_iff.mp h] at g;contradiction
    have p := m.low;rw [off] at p
    refine ⟨_ , .keep es g p u k w,?_⟩
    intro us
    unfold R5ZZoneBTRun.row at v
    rw [List.length_append,List.length_singleton] at e
    simp only [List.map_append,List.append_assoc,write_keep,v,Option.bind_eq_bind,Option.bind_some,e]
    rfl
  | @gap s n c cs p g l inv safe ih =>
    rintro t f a z rfl i vs w
    rw [read_cons,g] at w ⊢
    cases w with
    | @cons _ v _ vs x y =>
      obtain ⟨rel,⟨bs,k⟩⟩ := x
      obtain ⟨ws⟩ := v;change ws = _ at k;subst ws
      have lk := a.skip (c :: segment p cs).length (bs.length+1)
      obtain ⟨ds,m,b⟩ := ih lk rfl (i.skip _) y
      have e := shifted_exit lk (l.append _) (exit_drop p cs) safe m.same
      refine ⟨bare (f p) :: (paintAll t.length (f p) bs ++ ds),?_,?_⟩
      · have u := Align.gap l g inv rel (exit_drop p cs) e m
        rw [segment,List.takeWhile_append_dropWhile] at u;exact u
      have keyeq := i.get (a.live l);rw [a.key l] at keyeq
      intro us
      rw [show (skip t (bs.length+1)).length = t.length+(bs.length+1) by simp [skip],List.length_cons] at b
      simp only [List.map_cons,List.cons_append,write_gap,keyeq,plain,put_nil,Tree.cols,paintAll,
        List.length_map,List.length_cons,b,Option.bind_eq_bind,Option.bind_some]
      rfl


open R5ZTreeBT (Ready packet)
variable {d y : Forest}

abbrev AtRoot (R : Layer → Forest → Prop) (d y : Forest) :=
  Align R [none,some 0] [some 0] (·-1) 1 d.cols.tail y.cols.tail

theorem installed (u : Supplied d) (r : Paired R (lifted d).2 vs)
    (h : pack d vs = some y) : y = fullHead (dropBase y) ∧ AtRoot R d y := by
  have i : Inverse [some 0] [0] := empty_inverse.push
  obtain ⟨ds,m,b⟩ := written (promo_safe u) start_link rfl i r
  specialize b []
  rw [List.append_nil,List.length_singleton] at b
  change finish ((write [0] 1 (read true [none,some 0] 1 d.cols.tail).1 (vs.map plain)).bind
    (fun q => some ([]::q.1,q.2))) = some y at h
  rw [b] at h
  obtain rfl := Option.some.inj h;exact ⟨rfl,m⟩

end R5ZRaisedBT
