-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.Games.CordialityTreePathRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  with_unfolding_all
    exact D5.S3.Combinatorics.Games.CordialityTreePathRefutation.result
