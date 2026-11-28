import Wow.C40
import Wow.C72
import Wow.C84
import Wow.C133
import Wow.C189
import Wow.C199
import Wow.C372

/-!
# One named statement per problem

Each is the type of a theorem that Formal Conjectures states and tags as open, taken by name, at the
lowest universe: the vertices of the graph are a type in `Type`. Written by tools/import_wow.py.
-/

abbrev WowGoal.c40.Statement : Prop := type_of% @WrittenOnTheWallII.GraphConjecture40.conjecture40.{0}

abbrev WowGoal.c72.Statement : Prop := type_of% @WrittenOnTheWallII.GraphConjecture72.conjecture72.{0}

abbrev WowGoal.c84.Statement : Prop := type_of% @WrittenOnTheWallII.GraphConjecture84.conjecture84.{0}

abbrev WowGoal.c133.Statement : Prop := type_of% @WrittenOnTheWallII.GraphConjecture133.conjecture133.{0}

abbrev WowGoal.c189.Statement : Prop := type_of% @WrittenOnTheWallII.GraphConjecture189.conjecture189.{0}

abbrev WowGoal.c199.Statement : Prop := type_of% @WrittenOnTheWallII.GraphConjecture199.conjecture199.{0}

abbrev WowGoal.c372.Statement : Prop := type_of% @WrittenOnTheWallII.GraphConjecture372.conjecture372.{0}

abbrev WowGoal.c372_variants_two_paths.Statement : Prop := type_of% @WrittenOnTheWallII.GraphConjecture372.conjecture372.variants.two_paths.{0}

abbrev WowGoal.c372_variants_regularized.Statement : Prop := type_of% @WrittenOnTheWallII.GraphConjecture372.conjecture372.variants.regularized.{0}
