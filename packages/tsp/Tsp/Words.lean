import Tsp.Json

namespace Tsp

syntax "vocabulary " ident " where " (ppLine "| " ident str)+ : command

macro_rules
  | `(vocabulary $name where $[| $ctor $word]*) => do
    let toWord := Lean.mkIdent (name.getId ++ `word)
    let every := Lean.mkIdent (name.getId ++ `every)
    let dotted := ctor.map fun c => Lean.mkIdent (name.getId ++ c.getId)
    `(inductive $name where $[| $ctor:ident]*
        deriving BEq, DecidableEq, Repr, Inhabited
      def $toWord : $name → String $[| $dotted => $word]*
      def $every : List $name := [$dotted,*]
      instance : Enc $name := ⟨fun w => .str ($toWord w)⟩)

vocabulary Tone where
  | neutral "neutral" | accent "accent" | info "info" | success "success"
  | warning "warning" | error "error" | pending "pending" | muted "muted" | user "user"

vocabulary Token where
  | muted "muted" | dim "dim" | strong "strong" | em "em" | accent "accent"
  | success "success" | warning "warning" | error "error" | info "info"
  | pending "pending" | title "title" | code "code" | mono "mono" | path "path"
  | key "key" | link "link" | mark "mark" | statusModel "statusLineModel"
  | statusClean "statusLineGitClean" | statusChanged "statusLineGitDirty"
  | statusUnstaged "statusLineDirty" | statusStaged "statusLineStaged"
  | statusUntracked "statusLineUntracked"

vocabulary Gap where
  | none "none" | xs "xs" | sm "sm" | md "md" | lg "lg"

vocabulary Align where
  | start "start" | center "center" | «end» "end" | baseline "baseline" | stretch "stretch"

vocabulary Justify where
  | between "between" | «end» "end"

vocabulary Truncate where
  | «end» "end" | start "start" | middle "middle"

vocabulary Status where
  | pending "pending" | running "running" | done "done" | error "error" | cancelled "cancelled"

vocabulary ButtonVariant where
  | default "default" | primary "primary" | quiet "quiet" | danger "danger"

vocabulary Size where
  | sm "sm" | md "md" | lg "lg"

vocabulary ButtonsVariant where
  | joined "joined" | split "split" | toolbar "toolbar"

vocabulary TabsVariant where
  | underline "underline" | segmented "segmented"

vocabulary SelectVariant where
  | field "field" | quiet "quiet"

vocabulary MeterStyle where
  | bar "bar" | ring "ring" | blocks "blocks"

vocabulary ChartKind where
  | bars "bars" | spark "spark" | line "line" | area "area" | heatmap "heatmap"

vocabulary SliderFormat where
  | number "number" | percent "percent" | duration "duration"

vocabulary ElapsedFormat where
  | short "short" | clock "clock"

vocabulary EmptyVariant where
  | center "center" | inline "inline"

vocabulary Side where
  | right "right" | left "left" | bottom "bottom"

vocabulary Font where
  | sans "sans" | mono "mono"

vocabulary Icon where
  | arrowUp "arrow-up" | arrowDown "arrow-down" | arrowLeft "arrow-left" | arrowRight "arrow-right"
  | back "back" | forward "forward" | chevron "chev" | more "more" | grip "grip"
  | check "check" | x "x" | xCircle "x-circle" | warn "warn" | info "info" | help "help"
  | lock "lock" | key "key" | plus "plus" | minus "minus" | clock "clock" | timer "timer"
  | file "file" | folder "folder" | folderOpen "folder-open" | note "note" | image "image"
  | trash "trash" | history "history" | play "play" | pause "pause" | stop "stop"
  | loop "loop" | rewind "rewind" | fastForward "fast-forward" | «repeat» "repeat" | redo "redo" | undo "undo"
  | wave "wave" | «open» "open" | copy "copy" | layers "layers" | stack "stack"
  | eye "eye" | eyeOff "eye-off" | terminal "terminal" | server "server" | gauge "gauge"
  | activity "activity" | chart "chart" | plug "plug" | gear "gear" | tag "tag" | link "link"
  | search "search" | swap "swap" | list "list" | listChecks "list-checks" | pin "pin"
  | keyboard "keyboard" | user "user" | users "users" | brain "brain" | sparkle "sparkle"
  | lightbulb "lightbulb" | bolt "bolt" | flame "flame" | logIn "log-in" | logOut "log-out"
  | edit "edit" | branch "branch" | cpu "cpu" | model "model"

vocabulary Frame where
  | inline "inline" | card "card"

vocabulary TargetKind where
  | command "command" | path "path" | pattern "pattern" | query "query" | text "text"

vocabulary PickerLayout where
  | rows "rows" | cards "cards" | timeline "timeline" | tree "tree"

vocabulary PickerSearch where
  | head "head" | list "list" | bar "bar"

vocabulary FactFormat where
  | text "text" | num "num" | price "price" | bar "bar" | time "time" | elapsed "elapsed" | dim "dim"

theorem Tone.word_tells (a b : Tone) (other : a ≠ b) : a.word ≠ b.word := by
  intro h
  have all : ∀ a : Tone, a ∈ Tone.every := by intro a; cases a <;> simp [Tone.every]
  have every : Tone.every.all fun a => Tone.every.all fun b => a.word != b.word || decide (a = b) := by decide +kernel
  have := List.all_eq_true.1 (List.all_eq_true.1 every a (all a)) b (all b)
  exact other (by simpa [h] using this)

theorem Token.word_tells (a b : Token) (other : a ≠ b) : a.word ≠ b.word := by
  intro h
  have all : ∀ a : Token, a ∈ Token.every := by intro a; cases a <;> simp [Token.every]
  have every : Token.every.all fun a => Token.every.all fun b => a.word != b.word || decide (a = b) := by decide +kernel
  have := List.all_eq_true.1 (List.all_eq_true.1 every a (all a)) b (all b)
  exact other (by simpa [h] using this)

theorem Icon.word_tells (a b : Icon) (other : a ≠ b) : a.word ≠ b.word := by
  intro h
  have all : ∀ a : Icon, a ∈ Icon.every := by intro a; cases a <;> simp [Icon.every]
  have every : Icon.every.all fun a => Icon.every.all fun b => a.word != b.word || decide (a = b) := by decide +kernel
  have := List.all_eq_true.1 (List.all_eq_true.1 every a (all a)) b (all b)
  exact other (by simpa [h] using this)

end Tsp
