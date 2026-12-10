# LYNX_DEBUG=lean LYNX_CACHE=0 elixir descr.exs
# Prove the set operations of Elixir's type system, Module.Types.Descr.
#
# Laws:
#
#   * Empty type: a type meets none() in the empty type.
#   * Negation: a type does not meet its negation, and a type united with its negation
#     is the top type. A gradual type meets its negation in its dynamic part, so the
#     intersection is checked on its lower bound and the union on its upper bound.
#   * De Morgan: the negation of a union is the intersection of the negations. For the
#     optimized operations, so is the dual: the negation of an intersection is the
#     union of the negations.
#   * Bounds: intersections are included in their arguments, and unions include them.
#   * Agreement: the plain and optimized unions, intersections, differences, and
#     negations are equal.
#   * Distributivity: plain intersections distribute over plain unions.
#   * Function arity: the top function type of each arity is the arrow from that many
#     arguments of none() to term().
#   * Compatibility: a type is compatible with another when its static part is included
#     in the dynamic part of the other and the two meet.
#   * Order: subtyping is reflexive and transitive, two types are equal when each is a
#     subtype of the other, and two types are disjoint when their intersection is empty.
#   * Lattice: unions and intersections are commutative, associative, and idempotent,
#     absorb each other, and unions distribute over intersections. A type is a subtype
#     of another when their union is the other, and when their intersection is the first.
#   * Difference: for static types, a type is a subtype of another when their difference is
#     empty, a type is the union of its difference with another type and its intersection
#     with it, a difference is disjoint from the type it removes, and negating a type twice
#     gives it back.
#   * Tuples: fetching an index of a static type of tuples gives the least type including
#     the values of its tuples there, and :badindex exactly when one of them is too short.
#     Inserting a non-empty type at an index and fetching that index gives the type back,
#     and deleting that index gives the tuples back. Inserting is monotone in the tuples
#     and the inserted type.
#   * Maps: fetching a key of a static type of maps gives the least type including the
#     values of its maps there, and :badkey exactly when one of them lacks the key.
#     Getting the keys of given atoms and kinds of keys gives the least type including
#     the values of its maps at those keys, :error exactly when none of them holds such
#     a key, and :badmap exactly for types other than non-empty types of maps. Getting
#     a single atom key agrees with fetching it. Converting a static type of maps to lists
#     lists every key and value of its maps, for atom keys and keys of each kind, with
#     values only from its maps; its lists hold the empty list exactly when the type holds
#     the empty map, and are only the empty list exactly when all its maps are empty.
#     Constructing maps from pairs of static types holds, at each atom key, the type and
#     optional flag of the last pair of the key, or else the optional values of the atom
#     domain, and at the keys of each kind the union of the domain pairs naming it, or
#     else any value for open maps and none for closed ones, all of them least. Closed
#     maps are open maps, and the empty map is the closed map of no pairs.
#     Putting a non-empty static type at an atom key gives :badmap exactly for types
#     other than non-empty types of maps; fetching the key afterwards gives the type
#     back, and other keys are unchanged. Putting is monotone in the maps and the type,
#     keeps the maps whose key already holds such a value, and putting twice is putting
#     once. Deleting the key after putting it is deleting it from the maps. Putting keys
#     of any static key type is monotone too, in the maps, the keys, and the type.
#     Forcing a static value at an atom key with map_update/5 puts the key, and returns the
#     values its maps held there, as map_get/2 gets them. Keeping or rejecting missing keys
#     instead gives a badkey error when some map lacks the key, and otherwise does the same.
#     Keeping or rejecting at keys without named atoms gives an error exactly when map_get/2
#     finds no value there, and every mode reports a missing domain exactly for the kinds
#     of the key type no map holds a key of.
#   * Functions: applying a static function type to non-empty static arguments succeeds exactly when the type is
#     a non-empty type of functions in the arrow from the arguments to term(), and then the function type is in the
#     top function type of their arity and in the arrow from the arguments to the result. Function types that are
#     empty, or that hold other values than functions, give :badfun.
#
# The negation, De Morgan, and bounds laws hold for both the plain operations and the
# optimized ones the type checker uses.
#
# Types:
#
#   * The empty type law holds for any map, valid type or not.
#   * The other laws need the invariants Descr maintains, and cover the top type and the
#     types of bitmaps, atoms, functions, lists, tuples, and maps. Lists, tuples, maps,
#     maps with domains, and functions nest types at any depth: each law takes the
#     depth as an input.
#   * Gradual types, whose dynamic part includes their static part, for both parts.
#     Inserting, deleting, and replacing tuple elements of gradual types gives, as upper bound,
#     the operation on the upper bounds, and, for a static value, as lower bound, the operation
#     on the lower bound, whenever both succeed. The values of tuple elements of gradual types have
#     the values of their bounds as bounds, and so do fetched elements, which are optional when
#     optional in the upper bound, and when optional in the lower bound.
#     Updating and deleting static keys of gradual maps with static values gives, as lower bound,
#     the update of the lower bound, whenever both succeed.
#   * Recursive types, as Descr nodes wherever types nest: the node of any contractive group of
#     equations over basic types, lists, and tuples, such as the recursive tuple
#     t = nil or {term(), t}. The laws that take a node hold for every such node.
#
# Function types are modeled as sets of functions, whose arguments and returns are nested
# types. The plain negation and De Morgan laws also hold for static types whose function
# types hold any literals, modeled as Boolean combinations of arrows.
#
# Checked against Elixir v1.21.0-rc.1, Erlang/OTP 29.1.2.
# Source reference: ../elixir/lib/elixir/lib/module/types/descr.ex.
# These proofs depend on implementation details; rerun after Elixir upgrades.
# Set LYNX_PATH to verify against a local checkout of Lynx instead of the pinned commit.
lynx =
  case System.get_env("LYNX_PATH") do
    nil -> {:lynx, github: "josevalim/lynx", ref: "f47201015ca0cf311c55b693eb84752fe870026e"}
    path -> {:lynx, path: Path.expand(path)}
  end

Mix.install([lynx],
  system_env: [{"ELAN_TOOLCHAIN", String.trim(File.read!("lean-toolchain"))}]
)

ExUnit.start()

defmodule STTDescrProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity
  alias Module.Types.Descr

  # Static types of bitmaps and atoms in normal form: bitmaps are non-empty,
  # and so are unions of atoms.
  def valid?(descr) when is_map(descr), do: valid_fields?(:maps.to_list(descr))
  def valid?(_descr), do: false

  defp valid_fields?([{:bitmap, bits} | fields]),
    do: is_integer(bits) and bits >= 1 and bits <= 255 and valid_fields?(fields)

  defp valid_fields?([{:atom, {:union, set}} | fields]),
    do: atoms?(set) and map_size(set) > 0 and valid_fields?(fields)

  defp valid_fields?([{:atom, {:negation, set}} | fields]),
    do: atoms?(set) and valid_fields?(fields)

  defp valid_fields?([]), do: true
  defp valid_fields?(_fields), do: false

  # Version 2 sets are maps from their elements to [].
  defp atoms?(set) when is_map(set), do: atom_keys?(:maps.to_list(set))
  defp atoms?(_set), do: false

  defp atom_keys?([{atom, []} | rest]), do: is_atom(atom) and atom_keys?(rest)
  defp atom_keys?([]), do: true
  defp atom_keys?(_rest), do: false

  # The top type and types of bitmaps, atoms, functions, lists, tuples, and maps. Function
  # types are unions or negations of maps from arities to BDDs, whose literals are not
  # inspected. List elements and tails, tuple elements, map fields, and the arguments and
  # returns of nested functions nest types of bitmaps, atoms, functions, lists, tuples, and
  # maps, at most `depth` levels deep, and the recursive node `node` below, given as
  # `{depth, node}`. The laws take any depth as an input, so they hold for types of every depth.
  def depth?(depth), do: is_integer(depth) and depth >= 0

  # The recursive nodes of the laws: nodes {key, {:var, name}, env} that Descr.recursive/2
  # builds from contractive equations `env` over atom variables. Equations are the top type,
  # valid types, variables, unions, intersections, differences, negations, and lists, non-empty
  # lists and tuples of equations. They are contractive when no variable reaches itself outside
  # constructors: following the variables outside constructors stops within as many steps as
  # there are variables.
  def recursive_node?({key, {:var, name}, env}),
    do:
      is_integer(key) and is_atom(name) and is_map(env) and is_map_key(env, name) and
        equations?(:maps.to_list(env), env) and contractive?(:maps.keys(env), env)

  def recursive_node?(_node), do: false

  defp equations?([{_name, equation} | equations], env),
    do: equation?(equation, env) and equations?(equations, env)

  defp equations?([], _env), do: true

  defp equation?(:term, _env), do: true
  defp equation?({:var, name}, env), do: is_atom(name) and is_map_key(env, name)
  defp equation?({:or, left, right}, env), do: equation?(left, env) and equation?(right, env)
  defp equation?({:and, left, right}, env), do: equation?(left, env) and equation?(right, env)
  defp equation?({:diff, left, right}, env), do: equation?(left, env) and equation?(right, env)
  defp equation?({:not, equation}, env), do: equation?(equation, env)
  defp equation?({:list, equation}, env), do: equation?(equation, env)
  defp equation?({:non_empty_list, equation}, env), do: equation?(equation, env)

  defp equation?({:non_empty_list, equation, tail}, env),
    do: equation?(equation, env) and equation?(tail, env)

  defp equation?({:tuple, equations}, env), do: equation_list?(equations, env)
  defp equation?({:open_tuple, equations}, env), do: equation_list?(equations, env)
  defp equation?(descr, _env), do: valid?(descr)

  defp equation_list?([equation | equations], env),
    do: equation?(equation, env) and equation_list?(equations, env)

  defp equation_list?([], _env), do: true
  defp equation_list?(_equations, _env), do: false

  defp contractive?([name | names], env),
    do: guarded?({:var, name}, env, :maps.keys(env)) and contractive?(names, env)

  defp contractive?([], _env), do: true

  # The variables outside constructors of an equation stop within `fuel` steps.
  defp guarded?({:var, name}, env, [_ | fuel]), do: guarded?(:maps.get(name, env), env, fuel)
  defp guarded?({:var, _name}, _env, []), do: false
  defp guarded?({:or, left, right}, env, fuel), do: guarded?(left, env, fuel) and guarded?(right, env, fuel)
  defp guarded?({:and, left, right}, env, fuel), do: guarded?(left, env, fuel) and guarded?(right, env, fuel)
  defp guarded?({:diff, left, right}, env, fuel), do: guarded?(left, env, fuel) and guarded?(right, env, fuel)
  defp guarded?({:not, equation}, env, fuel), do: guarded?(equation, env, fuel)
  defp guarded?(_equation, _env, _fuel), do: true

  def negatable?(:term, _depth), do: true

  def negatable?(descr, depth) when is_map(descr),
    do: negatable_fields?(:maps.to_list(descr), depth)

  def negatable?(_descr, _depth), do: false

  defp negatable_fields?([field | fields], depth),
    do: negatable_field?(field, depth) and negatable_fields?(fields, depth)

  defp negatable_fields?([], _depth), do: true

  defp negatable_field?({:fun, {tag, arities}}, _depth) when tag in [:union, :negation],
    do: is_map(arities) and arity_bdds?(:maps.to_list(arities))

  defp negatable_field?(field, depth), do: nested_field?(field, depth)

  defp arity_bdds?([{_arity, bdd} | arities]), do: any_bdd?(bdd, :bottom) and arity_bdds?(arities)
  defp arity_bdds?([]), do: true

  # BDDs ordered by Erlang's term order, whose literals may hold anything.
  defp any_bdd?(:bdd_top, _lower), do: true
  defp any_bdd?(:bdd_bot, _lower), do: true
  defp any_bdd?({key, _, _} = leaf, lower), do: is_integer(key) and leaf > lower

  defp any_bdd?({hash, {key, _, _} = lit, c, u, d}, lower),
    do:
      is_integer(hash) and is_integer(key) and lit > lower and any_bdd?(c, lit) and
        any_bdd?(u, lit) and
        any_bdd?(d, lit)

  defp any_bdd?(_bdd, _lower), do: false

  # Nested types: the top type, the recursive node, valid types, or types of bitmaps, atoms,
  # functions, lists, tuples, and maps whose contents nest at most `depth - 1` levels. The
  # depth comes with the recursive node the types may hold, as `{depth, node}`.
  defp nested?(:term, _depth), do: true

  defp nested?({_, _, _} = other, {_depth, node}) when other === node,
    do: recursive_node?(other)

  defp nested?(type, {0, _node}), do: valid?(type)

  defp nested?(type, {depth, node}) when is_map(type),
    do: nested_fields?(:maps.to_list(type), {depth - 1, node})

  defp nested?(_type, _depth), do: false

  defp nested_fields?([field | fields], depth),
    do: nested_field?(field, depth) and nested_fields?(fields, depth)

  defp nested_fields?([], _depth), do: true

  defp nested_field?({:fun, {tag, arities}}, depth) when tag in [:union, :negation],
    do: is_map(arities) and fun_arities?(:maps.to_list(arities), depth)

  defp nested_field?({:list, bdd}, depth), do: list_bdd?(bdd, depth)
  defp nested_field?({:tuple, bdd}, depth), do: tuple_bdd?(bdd, depth)
  defp nested_field?({:map, bdd}, depth), do: map_bdd?(bdd, depth)
  defp nested_field?(field, _depth), do: valid_fields?([field])

  # Function types map arities to BDDs of function literals ordered by Erlang's
  # term order, whose arguments, as many as their arity, and return types are
  # nested types.
  defp fun_arities?([{arity, bdd} | arities], depth),
    do:
      is_integer(arity) and fun_bdd?(bdd, arity, :bottom, depth) and fun_arities?(arities, depth)

  defp fun_arities?([], _depth), do: true

  defp fun_bdd?(:bdd_top, _arity, _lower, _depth), do: true
  defp fun_bdd?(:bdd_bot, _arity, _lower, _depth), do: true

  defp fun_bdd?({_, _, _} = leaf, arity, lower, depth),
    do: fun_literal?(leaf, arity, lower, depth)

  defp fun_bdd?({hash, lit, c, u, d}, arity, lower, depth),
    do:
      is_integer(hash) and fun_literal?(lit, arity, lower, depth) and
        fun_bdd?(c, arity, lit, depth) and
        fun_bdd?(u, arity, lit, depth) and fun_bdd?(d, arity, lit, depth)

  defp fun_bdd?(_bdd, _arity, _lower, _depth), do: false

  defp fun_literal?({key, args, return} = lit, arity, lower, depth),
    do:
      is_integer(key) and lit > lower and elements?(args, depth) and length(args) == arity and
        nested?(return, depth)

  defp fun_literal?(_lit, _arity, _lower, _depth), do: false

  # List types are all non-empty lists, or BDDs of other list literals ordered
  # by Erlang's term order, whose element and tail types are nested types. Atoms
  # precede the tuples of literals.
  defp list_bdd?({key, :term, :term}, _depth), do: is_integer(key)
  defp list_bdd?(bdd, depth), do: ordered_bdd?(bdd, :bottom, depth)

  defp ordered_bdd?(:bdd_top, _lower, _depth), do: true
  defp ordered_bdd?(:bdd_bot, _lower, _depth), do: true
  defp ordered_bdd?({_, _, _} = leaf, lower, depth), do: list_literal?(leaf, lower, depth)

  defp ordered_bdd?({hash, lit, c, u, d}, lower, depth),
    do:
      is_integer(hash) and list_literal?(lit, lower, depth) and ordered_bdd?(c, lit, depth) and
        ordered_bdd?(u, lit, depth) and ordered_bdd?(d, lit, depth)

  defp ordered_bdd?(_bdd, _lower, _depth), do: false

  defp list_literal?({key, list, last} = lit, lower, depth),
    do:
      is_integer(key) and lit > lower and not (list == :term and last == :term) and
        nested?(list, depth) and nested?(last, depth)

  defp list_literal?(_lit, _lower, _depth), do: false

  # Tuple types are all tuples, or BDDs of other tuple literals ordered by
  # Erlang's term order, whose elements are nested types.
  defp tuple_bdd?({key, :open, []}, _depth), do: is_integer(key)
  defp tuple_bdd?(bdd, depth), do: ordered_tuple_bdd?(bdd, :bottom, depth)

  defp ordered_tuple_bdd?(:bdd_top, _lower, _depth), do: true
  defp ordered_tuple_bdd?(:bdd_bot, _lower, _depth), do: true
  defp ordered_tuple_bdd?({_, _, _} = leaf, lower, depth), do: tuple_literal?(leaf, lower, depth)

  defp ordered_tuple_bdd?({hash, lit, c, u, d}, lower, depth),
    do:
      is_integer(hash) and tuple_literal?(lit, lower, depth) and ordered_tuple_bdd?(c, lit, depth) and
        ordered_tuple_bdd?(u, lit, depth) and ordered_tuple_bdd?(d, lit, depth)

  defp ordered_tuple_bdd?(_bdd, _lower, _depth), do: false

  defp tuple_literal?({key, tag, elements} = lit, lower, depth) when tag in [:open, :closed],
    do:
      is_integer(key) and lit > lower and not (tag == :open and elements == []) and
        elements?(elements, depth)

  defp tuple_literal?(_lit, _lower, _depth), do: false

  defp elements?([element | elements], depth),
    do: nested?(element, depth) and elements?(elements, depth)

  defp elements?([], _depth), do: true
  defp elements?(_elements, _depth), do: false

  # Map types are all maps, or BDDs of other map literals ordered by Erlang's term order.
  # Their literals are open maps, closed maps, or maps with domains, the types of the values
  # of each kind of keys, and their fields and domains hold nested types.
  defp map_bdd?({key, :open, []}, _depth), do: is_integer(key)
  defp map_bdd?(bdd, depth), do: ordered_map_bdd?(bdd, :bottom, depth)

  defp ordered_map_bdd?(:bdd_top, _lower, _depth), do: true
  defp ordered_map_bdd?(:bdd_bot, _lower, _depth), do: true
  defp ordered_map_bdd?({_, _, _} = leaf, lower, depth), do: map_literal?(leaf, lower, depth)

  defp ordered_map_bdd?({hash, lit, c, u, d}, lower, depth),
    do:
      is_integer(hash) and map_literal?(lit, lower, depth) and ordered_map_bdd?(c, lit, depth) and
        ordered_map_bdd?(u, lit, depth) and ordered_map_bdd?(d, lit, depth)

  defp ordered_map_bdd?(_bdd, _lower, _depth), do: false

  defp map_literal?({key, tag, fields} = lit, lower, depth),
    do:
      is_integer(key) and lit > lower and map_tag?(tag, depth) and
        not (tag == :open and fields == []) and map_fields?(fields, depth)

  defp map_literal?(_lit, _lower, _depth), do: false

  defp map_tag?(tag, _depth) when tag in [:open, :closed], do: true
  defp map_tag?(domains, depth), do: map_domains?(domains, depth)

  defp map_domains?([{_kind, type} | domains], depth),
    do: nested?(type, depth) and map_domains?(domains, depth)

  defp map_domains?([], _depth), do: true
  defp map_domains?(_domains, _depth), do: false

  defp map_fields?([{_key, {type, optional?}} | fields], depth),
    do: is_boolean(optional?) and nested?(type, depth) and map_fields?(fields, depth)

  defp map_fields?([], _depth), do: true
  defp map_fields?(_fields, _depth), do: false

  # Any type: the top type or a map of fields, whose dynamic part, if any,
  # is the top type or a map. The fields may hold anything.
  def descr?(:term), do: true
  def descr?(%{dynamic: dynamic}), do: dynamic == :term or is_map(dynamic)
  def descr?(descr), do: is_map(descr)

  defp sorted_keys?([{key, _} | [{next, _} | _] = fields]),
    do: is_atom(key) and key < next and sorted_keys?(fields)

  defp sorted_keys?([{key, _}]), do: is_atom(key)
  defp sorted_keys?(_fields), do: true

  # Types of the laws on optimized operations: the top type, or negatable types whose tuple
  # and map literals are keyed as Descr keys them at every depth, so closed literals sort
  # before open ones: closed literals have negative keys, open ones other than the top
  # literals and those with domains have non-negative keys, and map literals have atom keys
  # in order and domains of the kinds Descr knows in order. Function types inside other
  # types have arities that are natural numbers, at least one when they are unions, and keyed
  # arguments and returns. The depth comes with the recursive node, as `{depth, node}`.
  def opt_negatable?(:term, _depth), do: true

  def opt_negatable?(descr, {depth, _node} = nested),
    do: negatable?(descr, nested) and keyed_fields?(:maps.to_list(descr), depth, false)

  defp arrows?(%{fun: fun}, {depth, _node} = nested),
    do: nested_field?({:fun, fun}, nested) and keyed_fields?([{:fun, fun}], depth, true)

  defp arrows?(_descr, _nested), do: true

  # Static types of the laws: the types above whose function types are arrows between nested types.
  def arrows_static?(descr, nested), do: opt_negatable?(descr, nested) and arrows?(descr, nested)

  # Gradual types of the laws: static types, or a static part and a dynamic part of those types, where the dynamic
  # part includes the static part, as Descr maintains. Inclusion is checked with Descr.
  def arrows_gradual?(%{dynamic: dynamic} = descr, nested) do
    static = Map.delete(descr, :dynamic)

    arrows_static?(static, nested) and arrows_static?(dynamic, nested) and
      Descr.empty?(Descr.bare_difference(static, dynamic))
  end

  def arrows_gradual?(descr, nested), do: arrows_static?(descr, nested)

  # Arguments of the laws on function application: lists of static types.
  def arguments?([arg | args], nested),
    do: arrows_static?(arg, nested) and arguments?(args, nested)

  def arguments?([], _nested), do: true
  def arguments?(_args, _nested), do: false

  # Arguments none of which is empty.
  def inhabited?([arg | args]), do: not Descr.empty?(arg) and inhabited?(args)
  def inhabited?([]), do: true

  # Arguments of the gradual laws on function application: lists of gradual types.
  def gradual_arguments?([arg | args], nested),
    do: arrows_gradual?(arg, nested) and gradual_arguments?(args, nested)

  def gradual_arguments?([], _nested), do: true
  def gradual_arguments?(_args, _nested), do: false

  # A gradual type at least as precise as another: the other's lower bound is in its own, and its upper bound in
  # the other's.
  def precise?(left, right),
    do:
      Descr.subtype?(Descr.lower_bound(right), Descr.lower_bound(left)) and
        Descr.subtype?(Descr.upper_bound(left), Descr.upper_bound(right))

  def all_precise?([left | lefts], [right | rights]),
    do: precise?(left, right) and all_precise?(lefts, rights)

  def all_precise?([], []), do: true
  def all_precise?(_lefts, _rights), do: false

  # A less precise type keeps a dynamic part when the precise one has one: Descr treats a dynamic part as gradual
  # even when it adds nothing to the bounds, as with dynamic(t) or t.
  def kept_dynamic?(%{dynamic: _}, other),
    do: is_map(other) and :erlang.is_map_key(:dynamic, other)

  def kept_dynamic?(_descr, _other), do: true

  # A static type between the bounds of a gradual type.
  def materializes?(static, gradual),
    do:
      Descr.subtype?(Descr.lower_bound(gradual), static) and
        Descr.subtype?(static, Descr.upper_bound(gradual))

  def all_materialize?([static | statics], [gradual | graduals]),
    do: materializes?(static, gradual) and all_materialize?(statics, graduals)

  def all_materialize?([], []), do: true
  def all_materialize?(_statics, _graduals), do: false

  # Arguments whose upper bounds are in the upper bounds of others.
  def uppers_in?([left | lefts], [right | rights]),
    do:
      Descr.subtype?(Descr.upper_bound(left), Descr.upper_bound(right)) and
        uppers_in?(lefts, rights)

  def uppers_in?([], []), do: true
  def uppers_in?(_lefts, _rights), do: false

  defp keyed?(:term, _depth), do: true
  defp keyed?({_, _, _}, _depth), do: true
  defp keyed?(_descr, 0), do: true
  defp keyed?(descr, depth), do: keyed_fields?(:maps.to_list(descr), depth - 1, true)

  defp keyed_fields?([{:fun, {tag, arities}} | fields], depth, true) when is_map(arities),
    do:
      (tag == :negation or map_size(arities) > 0) and
        keyed_arities?(:maps.to_list(arities), depth) and
        keyed_fields?(fields, depth, true)

  defp keyed_fields?([{:fun, _fun} | _fields], _depth, true), do: false

  defp keyed_fields?([{:tuple, bdd} | fields], depth, element?),
    do: keyed_tuple_bdd?(bdd, depth) and keyed_fields?(fields, depth, element?)

  defp keyed_fields?([{:map, bdd} | fields], depth, element?),
    do: keyed_map_bdd?(bdd, depth) and keyed_fields?(fields, depth, element?)

  defp keyed_fields?([{:list, bdd} | fields], depth, element?),
    do: keyed_list_bdd?(bdd, depth) and keyed_fields?(fields, depth, element?)

  defp keyed_fields?([_field | fields], depth, element?),
    do: keyed_fields?(fields, depth, element?)

  defp keyed_fields?([], _depth, _element?), do: true
  defp keyed_fields?(_fields, _depth, _element?), do: false

  defp keyed_tuple_bdd?({_, lit, c, u, d}, depth),
    do:
      keyed_tuple_bdd?(lit, depth) and keyed_tuple_bdd?(c, depth) and keyed_tuple_bdd?(u, depth) and
        keyed_tuple_bdd?(d, depth)

  defp keyed_tuple_bdd?({key, :closed, elements}, depth),
    do: key < 0 and keyed_elements?(elements, depth)

  defp keyed_tuple_bdd?({key, _tag, elements}, depth),
    do: (elements == [] or key >= 0) and keyed_elements?(elements, depth)

  defp keyed_tuple_bdd?(_bdd, _depth), do: true

  defp keyed_elements?([element | elements], depth),
    do: keyed?(element, depth) and keyed_elements?(elements, depth)

  defp keyed_elements?([], _depth), do: true
  defp keyed_elements?(_elements, _depth), do: false

  defp keyed_map_bdd?({_, lit, c, u, d}, depth),
    do:
      keyed_map_bdd?(lit, depth) and keyed_map_bdd?(c, depth) and keyed_map_bdd?(u, depth) and
        keyed_map_bdd?(d, depth)

  defp keyed_map_bdd?({key, :closed, fields}, depth),
    do: key < 0 and sorted_keys?(fields) and keyed_values?(fields, depth)

  defp keyed_map_bdd?({key, domains, fields}, depth) when is_list(domains),
    do:
      key >= 0 and domain_kinds?(domains) and keyed_domains?(domains, depth) and
        sorted_keys?(fields) and
        keyed_values?(fields, depth)

  defp keyed_map_bdd?({key, _tag, fields}, depth),
    do: (fields == [] or key >= 0) and sorted_keys?(fields) and keyed_values?(fields, depth)

  defp keyed_map_bdd?(_bdd, _depth), do: true

  defp keyed_values?([{_key, {type, _optional?}} | fields], depth),
    do: keyed?(type, depth) and keyed_values?(fields, depth)

  defp keyed_values?([], _depth), do: true
  defp keyed_values?(_fields, _depth), do: false

  defp domain_kinds?([{kind, _} | [{next, _} | _] = domains]),
    do: domain_kind?(kind) and kind < next and domain_kinds?(domains)

  defp domain_kinds?([{kind, _}]), do: domain_kind?(kind)
  defp domain_kinds?(_domains), do: true

  defp domain_kind?(kind)
       when kind in [:atom, :binary, :bitstring_no_binary, :float, :fun, :integer] or
              kind in [:list, :map, :pid, :port, :reference, :tuple],
       do: true

  defp domain_kind?(_kind), do: false

  defp keyed_domains?([{_kind, type} | domains], depth),
    do: keyed?(type, depth) and keyed_domains?(domains, depth)

  defp keyed_domains?([], _depth), do: true
  defp keyed_domains?(_domains, _depth), do: false

  # Function types inside other types have arities that are natural numbers, at least one when
  # they are unions, and keyed arguments and returns.
  defp keyed_arities?([{arity, bdd} | arities], depth),
    do:
      is_integer(arity) and arity >= 0 and keyed_fun_bdd?(bdd, depth) and
        keyed_arities?(arities, depth)

  defp keyed_arities?([], _depth), do: true
  defp keyed_arities?(_arities, _depth), do: false

  defp keyed_fun_bdd?({_, lit, c, u, d}, depth),
    do:
      keyed_fun_bdd?(lit, depth) and keyed_fun_bdd?(c, depth) and keyed_fun_bdd?(u, depth) and
        keyed_fun_bdd?(d, depth)

  defp keyed_fun_bdd?({_key, args, return}, depth),
    do: keyed_elements?(args, depth) and keyed?(return, depth)

  defp keyed_fun_bdd?(_bdd, _depth), do: true

  defp keyed_list_bdd?({_, lit, c, u, d}, depth),
    do:
      keyed_list_bdd?(lit, depth) and keyed_list_bdd?(c, depth) and keyed_list_bdd?(u, depth) and
        keyed_list_bdd?(d, depth)

  defp keyed_list_bdd?({_key, list, last}, depth), do: keyed?(list, depth) and keyed?(last, depth)
  defp keyed_list_bdd?(_bdd, _depth), do: true

  # Keys of map types, as lists of atoms and of kinds of keys that map domains name.
  def keys?(atoms, kinds), do: atom_list?(atoms) and kind_list?(kinds)

  defp atom_list?([atom | atoms]), do: is_atom(atom) and atom_list?(atoms)
  defp atom_list?(atoms), do: atoms == []

  defp kind_list?([kind | kinds]), do: domain_kind?(kind) and kind_list?(kinds)
  defp kind_list?(kinds), do: kinds == []

  # The type of the keys of the given atoms and kinds.
  def key_type([], kinds), do: kinds_type(kinds, Descr.none())
  def key_type(atoms, kinds), do: kinds_type(kinds, Descr.atom(atoms))

  # The type map_get/2 found, or none() when no map holds such a key.
  def got({:ok, type}), do: type
  def got(_), do: Descr.none()

  # The kinds of keys other than atoms, whose domains map_update/5 reports in {:baddomain, type} errors.
  def update_kinds,
    do: [
      :bitstring_no_binary,
      :binary,
      :integer,
      :float,
      :pid,
      :port,
      :reference,
      :fun,
      :tuple,
      :map,
      :list
    ]

  def has_baddomain?([{:baddomain, other} | errors], type),
    do:
      (Descr.subtype?(other, type) and Descr.subtype?(type, other)) or
        has_baddomain?(errors, type)

  def has_baddomain?([_ | errors], type), do: has_baddomain?(errors, type)
  def has_baddomain?(_errors, _type), do: false

  # Each domain of the key type is reported missing exactly when no map holds a key of that domain.
  def baddomains?(map, key, errors, [kind | kinds]),
    do:
      (Descr.disjoint?(kind_type(kind), key) or
         has_baddomain?(errors, kind_type(kind)) ==
           Descr.empty?(got(Descr.map_get(map, kind_type(kind))))) and
        baddomains?(map, key, errors, kinds)

  def baddomains?(_map, _key, _errors, []), do: true

  # Key types without named atoms: no atoms, all atoms, or all atoms but a finite set.
  def unnamed_keys?(key, atoms),
    do:
      keys?(atoms, []) and
        (Descr.disjoint?(key, Descr.atom()) or Descr.subtype?(Descr.atom(), key) or
           (atoms != [] and
              Descr.subtype?(Descr.opt_difference(Descr.atom(), key), Descr.atom(atoms))))

  # Results of tuple_fetch/2 that agree: the same element type, or the same error.
  def same_fetch?({false, left}, {false, right}), do: Descr.equal?(left, right)
  def same_fetch?(left, right), do: left == right

  # Results of map_get/2 that agree: the same value type, or the same error.
  def same_get?({:ok, left}, {:ok, right}), do: Descr.equal?(left, right)
  def same_get?(left, right), do: left == right

  # Maps holding an atom key.
  def has_key(atom), do: Descr.open_map([{atom, {Descr.term(), false}}])

  # Maps holding every one of the atom keys.
  def holding([atom | atoms]), do: Descr.bare_intersection(has_key(atom), holding(atoms))
  def holding([]), do: Descr.open_map()

  # The errors of the atom keys some map of a type lacks.
  def lacking(map, [atom | atoms]) do
    case Descr.subtype?(map, has_key(atom)) do
      true -> lacking(map, atoms)
      false -> [{:badkey, atom} | lacking(map, atoms)]
    end
  end

  def lacking(_map, []), do: []

  # The union of putting each of the atom keys.
  def puts(map, [atom | atoms], value),
    do: Descr.bare_union(elem(Descr.map_put_key(map, atom, value), 1), puts(map, atoms, value))

  def puts(_map, [], _value), do: Descr.none()

  # The union of putting each of the atom keys into the maps holding it.
  def updates(map, [atom | atoms], value) do
    holder = Descr.opt_intersection(map, has_key(atom))

    case Descr.empty?(holder) do
      true ->
        updates(map, atoms, value)

      false ->
        Descr.bare_union(
          elem(Descr.map_put_key(holder, atom, value), 1),
          updates(map, atoms, value)
        )
    end
  end

  def updates(_map, [], _value), do: Descr.none()

  # The maps updating the atom keys gives: the updated maps, and with :keep the maps lacking some key.
  def updated(map, atoms, value, :reject), do: updates(map, atoms, value)

  def updated(map, atoms, value, :keep),
    do: Descr.bare_union(updates(map, atoms, value), Descr.opt_difference(map, holding(atoms)))

  # Lists with the same elements, without duplicates.
  def permutation?(left, right),
    do: length(left) == length(right) and all_in?(left, right) and all_in?(right, left)

  defp all_in?([x | xs], ys), do: :lists.member(x, ys) and all_in?(xs, ys)
  defp all_in?([], _ys), do: true

  # Sizes of tuples, as lists of natural numbers.
  def sizes?([size | sizes]), do: is_integer(size) and size >= 0 and sizes?(sizes)
  def sizes?(sizes), do: sizes == []

  # The closed tuples of the given sizes whose elements are values of a type.
  def closed_tuples([size | sizes], value),
    do: Descr.bare_union(Descr.tuple(:lists.duplicate(size, value)), closed_tuples(sizes, value))

  def closed_tuples([], _value), do: Descr.none()

  defp kinds_type([kind | kinds], acc),
    do: kinds_type(kinds, Descr.bare_union(kind_type(kind), acc))

  defp kinds_type([], acc), do: acc

  defp kind_type(:atom), do: Descr.atom()
  defp kind_type(:binary), do: Descr.binary()
  defp kind_type(:bitstring_no_binary), do: Descr.bitstring_no_binary()
  defp kind_type(:float), do: Descr.float()
  defp kind_type(:fun), do: Descr.fun()
  defp kind_type(:integer), do: Descr.integer()

  defp kind_type(:list),
    do: Descr.bare_union(Descr.empty_list(), Descr.non_empty_list(Descr.term(), Descr.term()))

  defp kind_type(:map), do: Descr.open_map()
  defp kind_type(:pid), do: Descr.pid()
  defp kind_type(:port), do: Descr.port()
  defp kind_type(:reference), do: Descr.reference()
  defp kind_type(:tuple), do: Descr.tuple()

  # Maps whose keys of the given atoms and kinds hold values of a type: the open maps
  # holding them at each of those keys.
  def keys_hold(atoms, kinds, value),
    do: kinds_hold(kinds, value, atoms_hold(atoms, value, Descr.open_map()))

  defp atoms_hold([atom | atoms], value, acc),
    do:
      atoms_hold(
        atoms,
        value,
        Descr.bare_intersection(acc, Descr.open_map([{atom, {value, true}}]))
      )

  defp atoms_hold([], _value, acc), do: acc

  defp kinds_hold([kind | kinds], value, acc),
    do: kinds_hold(kinds, value, Descr.bare_intersection(acc, Descr.open_map([{[kind], value}])))

  defp kinds_hold([], _value, acc), do: acc

  # Pairs of map constructors: atom keys with types and optional flags, and lists of kinds of keys
  # with types, all of them static types of the given nesting.
  def map_pairs?([{key, {value, optional?}} | pairs], nested)
      when is_atom(key) and is_boolean(optional?),
      do: arrows_static?(value, nested) and map_pairs?(pairs, nested)

  def map_pairs?([{kinds, value} | pairs], nested) when is_list(kinds),
    do: kind_list?(kinds) and arrows_static?(value, nested) and map_pairs?(pairs, nested)

  def map_pairs?(pairs, _nested), do: pairs == []

  # The map constructors of open and closed maps.
  def construct(:open, pairs), do: Descr.open_map(pairs)
  def construct(:closed, pairs), do: Descr.closed_map(pairs)

  # The field a constructed map holds at an atom key: that of the last pair of the key, or the
  # optional values of the atom domain.
  def atom_field(tag, pairs, key) do
    case :lists.keyfind(key, 1, :lists.reverse(pairs)) do
      {^key, field} -> field
      false -> {domain_value(tag, pairs, :atom), true}
    end
  end

  # The values a constructed map holds at the keys of a kind: the union of the types of the pairs
  # naming the kind, or any value for open maps and none for closed ones.
  def domain_value(tag, pairs, kind), do: domain_value(pairs, kind, tag_value(tag), false)

  defp domain_value([{kinds, value} | pairs], kind, acc, found?) when is_list(kinds) do
    case kind_in?(kinds, kind) do
      true when found? -> domain_value(pairs, kind, Descr.bare_union(acc, value), true)
      true -> domain_value(pairs, kind, value, true)
      false -> domain_value(pairs, kind, acc, found?)
    end
  end

  defp domain_value([_pair | pairs], kind, acc, found?),
    do: domain_value(pairs, kind, acc, found?)

  defp domain_value([], _kind, acc, _found?), do: acc

  defp kind_in?([kind | kinds], other), do: kind == other or kind_in?(kinds, other)
  defp kind_in?([], _other), do: false

  defp tag_value(:open), do: Descr.term()
  defp tag_value(:closed), do: Descr.none()

  laws "static" do
    # Lines with negative tuple or map literals are not modeled, so their
    # emptiness is cut off.

    # Tuples are only padded to longer sizes, which never raises.
    cutoff(&ArgumentError.exception/1)

    # The laws do not inspect the domains that failed applications report.
    cutoff(&Descr.domain_to_flat_args/2)

    # Descr only uses version 2 sets, which are maps.
    cutoff(&:sets.get_slot/2)
    cutoff(&:sets.get_bucket/2)
    cutoff(&:sets.fold_set/3)
    cutoff(&:sets.filter_set/2)
    cutoff(&:sets.maybe_expand/1)
    cutoff(&:sets.maybe_contract/2)
    cutoff(&:sets.mk_seg/1)

    # Recursive types are unfolded on demand, so descr's recursion is partial.
    termination_suffix(&Descr.unfold/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.upper_bound/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.lower_bound/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.empty_seen?/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.bdd_union/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.bdd_difference/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.bdd_intersection/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.bdd_difference/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.opt_map_difference_strategy/5, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:orddict.merge/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.fields_merge_with_defaults/5, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.duplicate/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.opt_map_union_strategy/6, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.opt_tuple_fuse_elements/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.opt_tuple_union_leaf/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.empty_difference_subtype?/3, ~LEAN"partial_fixpoint", recur: true)

    termination_suffix(&Descr.iterator_empty_difference_subtype?/3, ~LEAN"partial_fixpoint",
      recur: true
    )

    termination_suffix(&Descr.fun_line_empty?/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.dynamic/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.fun_normalize/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.fun_apply/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.tuple_fetch/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.map_fetch_key/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.map_get/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.map_split_keys_and_domains/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.to_domain_keys/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:sets.fold_1/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.map_to_list/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.ukeymerge3_1/11, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.rukeymerge3_1/11, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.umergel/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.mergel/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.ukeymergel/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.fields_put_all_new/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.tuple_elim_sizes/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.tuple_delete_at/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.tuple_insert_at/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.tuple_values/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.map_union_all/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.map_update_static/5, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.map_update_unchecked/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.map_put/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.map_gradual/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Descr.map_get_static/2, ~LEAN"partial_fixpoint", recur: true)
    # Nested types are finite, so their specification terminates.
    termination_suffix(&__MODULE__.nested?/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.keyed?/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.sorted_keys?/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.domain_kinds?/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.equation?/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.guarded?/3, ~LEAN"partial_fixpoint", recur: true)

    postlude("descr")

    law(intersection_none_empty(descr),
      requires: descr?(descr),
      ensures: Descr.empty?(Descr.bare_intersection(descr, Descr.none())),
      proof: ~LEAN"""
      -- The proofs run from a depth of 100 on.
      refine ⟨100, fun depth deep => ?_⟩
      obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le' deep
      open Lynx Lynx.Term in
      simp only [«intersection_none_empty:requires/1»] at requires
      simp only [Lynx.apply_eq, «intersection_none_empty:ensures/1», Elixir.Module.Types.Descr.«none/0»]
      cases descr with
      | map X =>
        cases dynamic : mapLookup X (.atom "dynamic") with
        | none => simp [intersection_none_static (δ + 99) X dynamic, empty_none]
        | some Dy =>
          have inner : Dy = .atom "term" ∨ ∃ Y, Dy = .map Y := by
            simp [«descr?/1», getMapKeys_single, dynamic, Erlang.erlang.«==/2», Erlang.erlang.«is_map/1»] at requires
            cases Dy <;> simp_all
          simp [intersection_none_dynamic (δ + 99) X Dy dynamic inner, empty_none]
      | atom name =>
        by_cases top : name = "term"
        · subst top
          unfold Elixir.Module.Types.Descr.«bare_intersection/2»
          simp [empty_none]
        · simp [«descr?/1», top, Lynx.Term.getMapKeys, Erlang.erlang.«is_map/1»] at requires
      | _ => simp [«descr?/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_map/1»] at requires
      """
    )

    law(intersection_negation_empty(descr, depth, node),
      requires:
        (negatable?(descr, {depth, node}) or arrows_gradual?(descr, {depth, node})) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.empty?(
          Descr.lower_bound(Descr.bare_intersection(descr, Descr.bare_negation(descr)))
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «intersection_negation_empty:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: negatable inputs nest over the node's group, where the checks run, and gradual
      -- inputs are gradual types of the group, where negation crosses the bounds.
      obtain ⟨B, law⟩ := Nest.group_inter_neg_law canonical_node rn d descr canonical_descr
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «intersection_negation_empty:requires/3», Lynx.Term.true, Lynx.Except.orElse_eq_true,
        Lynx.Except.andAlso_eq_true] at requires
      simp only [Lynx.apply_eq, «intersection_negation_empty:ensures/3»]
      exact law depth hB (requires.1.imp id (·.2))
      """
    )

    law(opt_intersection_negation_empty(descr, depth, node),
      requires: arrows_gradual?(descr, {depth, node}) and (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.empty?(Descr.lower_bound(Descr.opt_intersection(descr, Descr.opt_negation(descr)))),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «opt_intersection_negation_empty:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, whose optimized operations climb
      -- one level of classes closed under lookups, so the second operation runs on the first one's results.
      obtain ⟨B, law⟩ := Nest.group_opt_inter_neg_law canonical_node rn d descr canonical_descr
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «opt_intersection_negation_empty:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨x, i, r₁, r₂, r₃, eq⟩ := law depth hB requires.1
      simp only [Lynx.apply_eq, «opt_intersection_negation_empty:ensures/3»]
      simp [r₁, r₂, r₃, eq]
      """
    )

    law(union_negation_term(descr, depth, node),
      requires:
        (negatable?(descr, {depth, node}) or arrows_gradual?(descr, {depth, node})) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.subtype?(
          Descr.term(),
          Descr.upper_bound(Descr.bare_union(descr, Descr.bare_negation(descr)))
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «union_negation_term:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: negatable inputs nest over the node's group, where the checks run, and gradual
      -- inputs are gradual types of the group, where negation crosses the bounds.
      obtain ⟨B, law⟩ := Nest.group_union_neg_law canonical_node rn d descr canonical_descr
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «union_negation_term:requires/3», Lynx.Term.true, Lynx.Except.orElse_eq_true,
        Lynx.Except.andAlso_eq_true] at requires
      simp only [Lynx.apply_eq, «union_negation_term:ensures/3»]
      exact law depth hB (requires.1.imp id (·.2))
      """
    )

    law(opt_union_negation_term(descr, depth, node),
      requires: arrows_gradual?(descr, {depth, node}) and (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.subtype?(
          Descr.term(),
          Descr.upper_bound(Descr.opt_union(descr, Descr.opt_negation(descr)))
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «opt_union_negation_term:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, whose optimized operations climb
      -- one level of classes closed under lookups, so the second operation runs on the first one's results.
      obtain ⟨B, law⟩ := Nest.group_opt_union_neg_law canonical_node rn d descr canonical_descr
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «opt_union_negation_term:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨x, u, r₁, r₂, r₃, sub⟩ := law depth hB requires.1
      simp only [Lynx.apply_eq, «opt_union_negation_term:ensures/3»]
      simp [Elixir.Module.Types.Descr.«term/0», r₁, r₂, r₃, sub]
      """
    )

    law(de_morgan_union(left, right, depth, node),
      requires:
        ((negatable?(left, {depth, node}) and negatable?(right, {depth, node})) or
           (arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}))) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(
          Descr.bare_negation(Descr.bare_union(left, right)),
          Descr.bare_intersection(Descr.bare_negation(left), Descr.bare_negation(right))
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «de_morgan_union:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: negatable inputs nest over the node's group, where the checks run, and gradual
      -- inputs are gradual types of the group, where negation crosses the bounds.
      obtain ⟨B, law⟩ := Nest.group_de_morgan_union_law canonical_node rn d left right canonical_left canonical_right
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «de_morgan_union:requires/4», Lynx.Term.true, Lynx.Except.orElse_eq_true,
        Lynx.Except.andAlso_eq_true] at requires
      simp only [Lynx.apply_eq, «de_morgan_union:ensures/4»]
      exact law depth hB (requires.1.imp id (·.2))
      """
    )

    law(opt_de_morgan_union(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(
          Descr.opt_negation(Descr.opt_union(left, right)),
          Descr.opt_intersection(Descr.opt_negation(left), Descr.opt_negation(right))
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «opt_de_morgan_union:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, whose optimized operations climb
      -- one level of classes closed under lookups, so the second operation runs on the first one's results.
      obtain ⟨B, law⟩ := Nest.group_opt_de_morgan_union_law canonical_node rn d left right canonical_left canonical_right
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «opt_de_morgan_union:requires/4», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨u, x, nl, nr, y, r₁, r₂, r₃, r₄, r₅, eq⟩ := law depth hB requires.1
      simp only [Lynx.apply_eq, «opt_de_morgan_union:ensures/4»]
      simp [r₁, r₂, r₃, r₄, r₅, eq]
      """
    )

    law(opt_de_morgan_intersection(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(
          Descr.opt_negation(Descr.opt_intersection(left, right)),
          Descr.opt_union(Descr.opt_negation(left), Descr.opt_negation(right))
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «opt_de_morgan_intersection:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, whose optimized operations climb
      -- one level of classes closed under lookups, so the second operation runs on the first one's results.
      obtain ⟨B, law⟩ := Nest.group_opt_de_morgan_inter_law canonical_node rn d left right canonical_left canonical_right
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «opt_de_morgan_intersection:requires/4», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨i, x, nl, nr, y, r₁, r₂, r₃, r₄, r₅, eq⟩ := law depth hB requires.1
      simp only [Lynx.apply_eq, «opt_de_morgan_intersection:ensures/4»]
      simp [r₁, r₂, r₃, r₄, r₅, eq]
      """
    )

    law(opt_intersection_subtype(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.subtype?(Descr.opt_intersection(left, right), left) and
          Descr.subtype?(Descr.opt_intersection(left, right), right),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «opt_intersection_subtype:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, which lie in a semantic class with
      -- exact checks where the optimized operations run and act on both bounds.
      obtain ⟨B, law⟩ := Nest.group_opt_inter_sub_law canonical_node rn d left right canonical_left canonical_right
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «opt_intersection_subtype:requires/4», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨i, r₁, s₁, s₂⟩ := law depth hB requires.1
      simp only [Lynx.apply_eq, «opt_intersection_subtype:ensures/4»]
      simp [r₁, s₁, s₂]
      """
    )

    law(opt_union_supertype(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.subtype?(left, Descr.opt_union(left, right)) and
          Descr.subtype?(right, Descr.opt_union(left, right)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «opt_union_supertype:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, which lie in a semantic class with
      -- exact checks where the optimized operations run and act on both bounds.
      obtain ⟨B, law⟩ := Nest.group_opt_union_sup_law canonical_node rn d left right canonical_left canonical_right
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «opt_union_supertype:requires/4», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨u, r₁, s₁, s₂⟩ := law depth hB requires.1
      simp only [Lynx.apply_eq, «opt_union_supertype:ensures/4»]
      simp [r₁, s₁, s₂]
      """
    )

    law(intersection_subtype(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.subtype?(Descr.bare_intersection(left, right), left) and
          Descr.subtype?(Descr.bare_intersection(left, right), right),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «intersection_subtype:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «intersection_subtype:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1
      have gb := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨i, r₁, s₁, s₂⟩ := Nest.gg_inter_sub pk ga gb hK
      simp only [Lynx.apply_eq, «intersection_subtype:ensures/4»]
      simp [r₁, s₁, s₂]
      """
    )

    law(union_supertype(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.subtype?(left, Descr.bare_union(left, right)) and
          Descr.subtype?(right, Descr.bare_union(left, right)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «union_supertype:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «union_supertype:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1
      have gb := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨u, r₁, s₁, s₂⟩ := Nest.gg_union_sup pk ga gb hK
      simp only [Lynx.apply_eq, «union_supertype:ensures/4»]
      simp [r₁, s₁, s₂]
      """
    )

    law(opt_union_equal(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures: Descr.equal?(Descr.bare_union(left, right), Descr.opt_union(left, right)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «opt_union_equal:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, which lie in a semantic class with
      -- exact checks where the optimized operations run and act on both bounds.
      obtain ⟨B, law⟩ := Nest.group_opt_union_equal_law canonical_node rn d left right canonical_left canonical_right
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «opt_union_equal:requires/4», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨c, u, r₁, r₂, eq⟩ := law depth hB requires.1
      simp only [Lynx.apply_eq, «opt_union_equal:ensures/4»]
      simp [r₁, r₂, eq]
      """
    )

    law(opt_intersection_equal(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(Descr.bare_intersection(left, right), Descr.opt_intersection(left, right)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «opt_intersection_equal:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, which lie in a semantic class with
      -- exact checks where the optimized operations run and act on both bounds.
      obtain ⟨B, law⟩ := Nest.group_opt_inter_equal_law canonical_node rn d left right canonical_left canonical_right
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «opt_intersection_equal:requires/4», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨c, u, r₁, r₂, eq⟩ := law depth hB requires.1
      simp only [Lynx.apply_eq, «opt_intersection_equal:ensures/4»]
      simp [r₁, r₂, eq]
      """
    )

    law(intersection_union_distributive(descr, left, right, depth, node),
      requires:
        arrows_gradual?(descr, {depth, node}) and arrows_gradual?(left, {depth, node}) and
          arrows_gradual?(right, {depth, node}) and (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(
          Descr.bare_intersection(descr, Descr.bare_union(left, right)),
          Descr.bare_union(
            Descr.bare_intersection(descr, left),
            Descr.bare_intersection(descr, right)
          )
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «intersection_union_distributive:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [descr, left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «intersection_union_distributive:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg descr (by simp) canonical_descr depth (by omega) requires.1.1
      have gb := gg left (by simp) canonical_left depth (by omega) requires.1.2
      have gc := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c₁, c₂, c₃, c₄, c₅, r₁, r₂, r₃, r₄, r₅, eq⟩ := Nest.gg_inter_distrib pk ga gb gc hK
      simp only [Lynx.apply_eq, «intersection_union_distributive:ensures/5»]
      simp [r₁, r₂, r₃, r₄, r₅, eq, Lynx.Term.true]
      """
    )

    law(opt_negation_equal(descr, depth, node),
      requires: arrows_gradual?(descr, {depth, node}) and (depth?(depth) and recursive_node?(node)),
      ensures: Descr.equal?(Descr.bare_negation(descr), Descr.opt_negation(descr)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «opt_negation_equal:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, which lie in a semantic class with
      -- exact checks where the optimized operations run and act on both bounds.
      obtain ⟨B, law⟩ := Nest.group_opt_neg_equal_law canonical_node rn d descr canonical_descr
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «opt_negation_equal:requires/3», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨c, u, r₁, r₂, eq⟩ := law depth hB requires.1
      simp only [Lynx.apply_eq, «opt_negation_equal:ensures/3»]
      simp [r₁, r₂, eq]
      """
    )

    law(opt_difference_equal(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(Descr.bare_difference(left, right), Descr.opt_difference(left, right)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «opt_difference_equal:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, which lie in a semantic class with
      -- exact checks where the optimized operations run and act on both bounds.
      obtain ⟨B, law⟩ := Nest.group_opt_diff_equal_law canonical_node rn d left right canonical_left canonical_right
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «opt_difference_equal:requires/4», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨c, u, r₁, r₂, eq⟩ := law depth hB requires.1
      simp only [Lynx.apply_eq, «opt_difference_equal:ensures/4»]
      simp [r₁, r₂, eq]
      """
    )

    law(fun_arity_equal(arity),
      requires: is_integer(arity) and arity >= 0,
      ensures:
        Descr.equal?(
          Descr.fun(arity),
          Descr.fun(:lists.duplicate(arity, Descr.none()), Descr.term())
        ),
      proof: ~LEAN"""
      open Lynx Lynx.Term in
      obtain ⟨n, rfl⟩ : ∃ n : Nat, arity = .integer n := by
        simp only [«fun_arity_equal:requires/1»] at requires
        cases arity <;> simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Term.true, Erlang.erlang.«>=/2»,
          Int.isGE_compare] at requires
        rename_i z
        exact ⟨z.toNat, by simp only [Term.integer.injEq]; omega⟩
      -- The proofs run from a depth of 100 on.
      refine ⟨100, fun depth deep => ?_⟩
      obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le' deep
      obtain ⟨right, run, eq⟩ := fun_arity_equal_run n (δ + 100) (by omega)
      simp only [Lynx.apply_eq, «fun_arity_equal:ensures/1»]
      simp [fun_arity_run, Elixir.Module.Types.Descr.«none/0», dup_nat, Elixir.Module.Types.Descr.«term/0», run, eq,
        Term.true]
      """
    )

    law(compatible_bounds(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.compatible?(left, right) ==
          (Descr.subtype?(Descr.lower_bound(left), Descr.upper_bound(right)) and
             not Descr.disjoint?(left, right)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «compatible_bounds:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «compatible_bounds:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1
      have gb := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨b, r₁, r₂⟩ := Nest.gg_compatible pk ga gb (m := depth) (by omega)
      simp only [Lynx.apply_eq, «compatible_bounds:ensures/4»]
      simp [r₁, Nest.lower_bound_run ga.shape, Nest.upper_bound_run gb.ub, r₂, Erlang.erlang.«==/2», Lynx.Term.true]
      """
    )

    law(subtype_reflexive(descr),
      requires: descr?(descr),
      ensures: Descr.subtype?(descr, descr),
      proof: ~LEAN"""
      -- The proofs run from a depth of 1 on.
      refine ⟨1, fun depth _ => ?_⟩
      open Lynx Lynx.Term in
      simp only [«subtype_reflexive:requires/1»] at requires
      simp only [Lynx.apply_eq, «subtype_reflexive:ensures/1»]
      cases descr with
      | map X => simp [Nest.subtype_refl _ (Or.inr ⟨X, rfl⟩), Term.true]
      | atom name =>
        by_cases top : name = "term"
        · subst top; simp [Nest.subtype_refl _ (Or.inl rfl), Term.true]
        · simp [«descr?/1», top, Lynx.Term.getMapKeys, Erlang.erlang.«is_map/1»] at requires
      | _ => simp [«descr?/1», Lynx.Term.getMapKeys, Erlang.erlang.«is_map/1»] at requires
      """
    )

    law(subtype_transitive(left, middle, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(middle, {depth, node}) and
          arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        not (Descr.subtype?(left, middle) and Descr.subtype?(middle, right)) or
          Descr.subtype?(left, right),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «subtype_transitive:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where subtyping is exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, middle, right]
      refine ⟨max bound K, fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «subtype_transitive:requires/5», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth hK requires.1.1
      have gb := gg middle (by simp) canonical_middle depth hK requires.1.2
      have gc := gg right (by simp) canonical_right depth hK requires.2
      rw [Lynx.apply_eq, «subtype_transitive:ensures/5», Nest.gg_sub pk ga gb hK, Nest.gg_sub pk gb gc hK,
        Nest.gg_sub pk ga gc hK]
      by_cases h₁ : Nest.GSub Nd L N (d + 1) (Nest.lower left) (Nest.lower middle) ∧
          Nest.GSub Nd L N (d + 1) (Nest.upper left) (Nest.upper middle)
      · by_cases h₂ : Nest.GSub Nd L N (d + 1) (Nest.lower middle) (Nest.lower right) ∧
            Nest.GSub Nd L N (d + 1) (Nest.upper middle) (Nest.upper right)
        · have h₃ : Nest.GSub Nd L N (d + 1) (Nest.lower left) (Nest.lower right) ∧
              Nest.GSub Nd L N (d + 1) (Nest.upper left) (Nest.upper right) :=
            ⟨fun v h => h₂.1 v (h₁.1 v h), fun v h => h₂.2 v (h₁.2 v h)⟩
          simp [Nest.bp_true.mpr h₁, Nest.bp_true.mpr h₂, Nest.bp_true.mpr h₃, boolAtom, Lynx.Except.andAlso]
        · simp [Nest.bp_true.mpr h₁, Nest.bp_false.mpr h₂, boolAtom, Lynx.Except.andAlso]
      · simp [Nest.bp_false.mpr h₁, boolAtom, Lynx.Except.andAlso]
      """
    )

    law(equal_subtype(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(left, right) == (Descr.subtype?(left, right) and Descr.subtype?(right, left)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «equal_subtype:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where equality and subtyping are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound K, fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «equal_subtype:requires/4», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth hK requires.1
      have gb := gg right (by simp) canonical_right depth hK requires.2
      obtain ⟨s₁, s₂, r₁, r₂, r₃⟩ := Nest.gg_equal_runs pk ga gb hK
      simp only [Lynx.apply_eq, «equal_subtype:ensures/4»]
      cases s₁ <;> cases s₂ <;> simp [r₁, r₂, r₃, boolAtom, Lynx.Except.andAlso, Erlang.erlang.«==/2», Lynx.Term.true]
      """
    )

    law(disjoint_empty(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures: Descr.disjoint?(left, right) == Descr.empty?(Descr.bare_intersection(left, right)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «disjoint_empty:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «disjoint_empty:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1
      have gb := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c, s, run, r₁, r₂⟩ := Nest.gg_disj_empty pk ga gb hK
      simp only [Lynx.apply_eq, «disjoint_empty:ensures/4»]
      cases s <;> simp [run, r₁, r₂, boolAtom, Erlang.erlang.«==/2», Lynx.Term.true]
      """
    )

    law(union_commutative(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures: Descr.equal?(Descr.bare_union(left, right), Descr.bare_union(right, left)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «union_commutative:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «union_commutative:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1
      have gb := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c₁, c₂, r₁, r₂, eq⟩ := Nest.gg_union_comm pk ga gb hK
      simp only [Lynx.apply_eq, «union_commutative:ensures/4»]
      simp [r₁, r₂, eq, Lynx.Term.true]
      """
    )

    law(intersection_commutative(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(Descr.bare_intersection(left, right), Descr.bare_intersection(right, left)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «intersection_commutative:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «intersection_commutative:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1
      have gb := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c₁, c₂, r₁, r₂, eq⟩ := Nest.gg_inter_comm pk ga gb hK
      simp only [Lynx.apply_eq, «intersection_commutative:ensures/4»]
      simp [r₁, r₂, eq, Lynx.Term.true]
      """
    )

    law(union_associative(left, middle, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(middle, {depth, node}) and
          arrows_gradual?(right, {depth, node}) and (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(
          Descr.bare_union(Descr.bare_union(left, middle), right),
          Descr.bare_union(left, Descr.bare_union(middle, right))
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «union_associative:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, middle, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «union_associative:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1.1
      have gb := gg middle (by simp) canonical_middle depth (by omega) requires.1.2
      have gc := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c₁, c₂, c₃, c₄, r₁, r₂, r₃, r₄, eq⟩ := Nest.gg_union_assoc pk ga gb gc hK
      simp only [Lynx.apply_eq, «union_associative:ensures/5»]
      simp [r₁, r₂, r₃, r₄, eq, Lynx.Term.true]
      """
    )

    law(intersection_associative(left, middle, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(middle, {depth, node}) and
          arrows_gradual?(right, {depth, node}) and (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(
          Descr.bare_intersection(Descr.bare_intersection(left, middle), right),
          Descr.bare_intersection(left, Descr.bare_intersection(middle, right))
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «intersection_associative:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, middle, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «intersection_associative:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1.1
      have gb := gg middle (by simp) canonical_middle depth (by omega) requires.1.2
      have gc := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c₁, c₂, c₃, c₄, r₁, r₂, r₃, r₄, eq⟩ := Nest.gg_inter_assoc pk ga gb gc hK
      simp only [Lynx.apply_eq, «intersection_associative:ensures/5»]
      simp [r₁, r₂, r₃, r₄, eq, Lynx.Term.true]
      """
    )

    law(union_idempotent(descr, depth, node),
      requires: arrows_gradual?(descr, {depth, node}) and (depth?(depth) and recursive_node?(node)),
      ensures: Descr.equal?(Descr.bare_union(descr, descr), descr),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «union_idempotent:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [descr]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «union_idempotent:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg descr (by simp) canonical_descr depth (by omega) requires
      obtain ⟨c, r₁, eq⟩ := Nest.gg_union_idem pk ga hK
      simp only [Lynx.apply_eq, «union_idempotent:ensures/3»]
      simp [r₁, eq, Lynx.Term.true]
      """
    )

    law(intersection_idempotent(descr, depth, node),
      requires: arrows_gradual?(descr, {depth, node}) and (depth?(depth) and recursive_node?(node)),
      ensures: Descr.equal?(Descr.bare_intersection(descr, descr), descr),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «intersection_idempotent:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [descr]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «intersection_idempotent:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg descr (by simp) canonical_descr depth (by omega) requires
      obtain ⟨c, r₁, eq⟩ := Nest.gg_inter_idem pk ga hK
      simp only [Lynx.apply_eq, «intersection_idempotent:ensures/3»]
      simp [r₁, eq, Lynx.Term.true]
      """
    )

    law(union_absorption(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures: Descr.equal?(Descr.bare_union(left, Descr.bare_intersection(left, right)), left),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «union_absorption:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «union_absorption:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1
      have gb := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c₁, c₂, r₁, r₂, eq⟩ := Nest.gg_union_absorb pk ga gb hK
      simp only [Lynx.apply_eq, «union_absorption:ensures/4»]
      simp [r₁, r₂, eq, Lynx.Term.true]
      """
    )

    law(intersection_absorption(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures: Descr.equal?(Descr.bare_intersection(left, Descr.bare_union(left, right)), left),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «intersection_absorption:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «intersection_absorption:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1
      have gb := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c₁, c₂, r₁, r₂, eq⟩ := Nest.gg_inter_absorb pk ga gb hK
      simp only [Lynx.apply_eq, «intersection_absorption:ensures/4»]
      simp [r₁, r₂, eq, Lynx.Term.true]
      """
    )

    law(union_intersection_distributive(descr, left, right, depth, node),
      requires:
        arrows_gradual?(descr, {depth, node}) and arrows_gradual?(left, {depth, node}) and
          arrows_gradual?(right, {depth, node}) and (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(
          Descr.bare_union(descr, Descr.bare_intersection(left, right)),
          Descr.bare_intersection(Descr.bare_union(descr, left), Descr.bare_union(descr, right))
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «union_intersection_distributive:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [descr, left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «union_intersection_distributive:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg descr (by simp) canonical_descr depth (by omega) requires.1.1
      have gb := gg left (by simp) canonical_left depth (by omega) requires.1.2
      have gc := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c₁, c₂, c₃, c₄, c₅, r₁, r₂, r₃, r₄, r₅, eq⟩ := Nest.gg_union_distrib pk ga gb gc hK
      simp only [Lynx.apply_eq, «union_intersection_distributive:ensures/5»]
      simp [r₁, r₂, r₃, r₄, r₅, eq, Lynx.Term.true]
      """
    )

    law(subtype_union(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures: Descr.subtype?(left, right) == Descr.equal?(Descr.bare_union(left, right), right),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «subtype_union:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «subtype_union:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1
      have gb := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c, s, r₁, r₂, r₃⟩ := Nest.gg_sub_union pk ga gb hK
      simp only [Lynx.apply_eq, «subtype_union:ensures/4»]
      cases s <;> simp [r₁, r₂, r₃, boolAtom, Erlang.erlang.«==/2», Lynx.Term.true]
      """
    )

    law(subtype_intersection(left, right, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.subtype?(left, right) == Descr.equal?(Descr.bare_intersection(left, right), left),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «subtype_intersection:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «subtype_intersection:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      replace requires := requires.1
      have ga := gg left (by simp) canonical_left depth (by omega) requires.1
      have gb := gg right (by simp) canonical_right depth (by omega) requires.2
      obtain ⟨c, s, r₁, r₂, r₃⟩ := Nest.gg_sub_inter pk ga gb hK
      simp only [Lynx.apply_eq, «subtype_intersection:ensures/4»]
      cases s <;> simp [r₁, r₂, r₃, boolAtom, Erlang.erlang.«==/2», Lynx.Term.true]
      """
    )

    law(subtype_difference(left, right, depth, node),
      requires:
        arrows_static?(left, {depth, node}) and arrows_static?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures: Descr.subtype?(left, right) == Descr.empty?(Descr.bare_difference(left, right)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on.
      open Lynx Lynx.Term in
      simp only [«subtype_difference:requires/4», Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec requires.2
      -- Any recursive node: the inputs are types with arrows of the node's group, where the checks are exact.
      obtain ⟨Nd, L, N, K, pk, st⟩ := Nest.group_static_inputs canonical_node rn d [left, right]
      obtain ⟨c, s, run⟩ := Nest.g_sub_diff pk (st left (by simp) canonical_left requires.1.1)
        (st right (by simp) canonical_right requires.1.2)
      refine ⟨K + 3, fun depth hK => ?_⟩
      obtain ⟨r₁, r₂, r₃⟩ := run depth hK
      simp only [Lynx.apply_eq, «subtype_difference:ensures/4»]
      cases s <;> simp [r₁, r₂, r₃, boolAtom, Erlang.erlang.«==/2», Term.true]
      """
    )

    law(difference_partition(left, right, depth, node),
      requires:
        arrows_static?(left, {depth, node}) and arrows_static?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.equal?(
          Descr.bare_union(
            Descr.bare_difference(left, right),
            Descr.bare_intersection(left, right)
          ),
          left
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on.
      open Lynx Lynx.Term in
      simp only [«difference_partition:requires/4», Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec requires.2
      -- Any recursive node: the inputs are types with arrows of the node's group, where the checks are exact.
      obtain ⟨Nd, L, N, K, pk, st⟩ := Nest.group_static_inputs canonical_node rn d [left, right]
      obtain ⟨c₁, c₂, c, run⟩ := Nest.g_partition pk (st left (by simp) canonical_left requires.1.1)
        (st right (by simp) canonical_right requires.1.2)
      refine ⟨K + 3, fun depth hK => ?_⟩
      obtain ⟨r₁, r₂, r₃, eq⟩ := run depth hK
      simp only [Lynx.apply_eq, «difference_partition:ensures/4»]
      simp [r₁, r₂, r₃, eq, Term.true]
      """
    )

    law(difference_disjoint(left, right, depth, node),
      requires:
        arrows_static?(left, {depth, node}) and arrows_static?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures: Descr.disjoint?(Descr.bare_difference(left, right), right),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on.
      open Lynx Lynx.Term in
      simp only [«difference_disjoint:requires/4», Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec requires.2
      -- Any recursive node: the inputs are types with arrows of the node's group, where the checks are exact.
      obtain ⟨Nd, L, N, K, pk, st⟩ := Nest.group_static_inputs canonical_node rn d [left, right]
      obtain ⟨c, run⟩ := Nest.g_diff_disj pk (st left (by simp) canonical_left requires.1.1)
        (st right (by simp) canonical_right requires.1.2)
      refine ⟨K + 3, fun depth hK => ?_⟩
      obtain ⟨r₁, r₂⟩ := run depth hK
      simp only [Lynx.apply_eq, «difference_disjoint:ensures/4»]
      simp [r₁, r₂, Term.true]
      """
    )

    law(negation_involutive(descr, depth, node),
      requires: arrows_static?(descr, {depth, node}) and (depth?(depth) and recursive_node?(node)),
      ensures: Descr.equal?(Descr.bare_negation(Descr.bare_negation(descr)), descr),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on.
      open Lynx Lynx.Term in
      simp only [«negation_involutive:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec requires.2
      -- Any recursive node: the input is a type with arrows of the node's group, where the checks are exact.
      obtain ⟨Nd, L, N, K, pk, st⟩ := Nest.group_static_inputs canonical_node rn d [descr]
      obtain ⟨c₁, c₂, run⟩ := Nest.g_neg_neg pk (st descr (by simp) canonical_descr requires.1)
      refine ⟨K + 3, fun depth hK => ?_⟩
      obtain ⟨r₁, r₂, eq⟩ := run depth hK
      simp only [Lynx.apply_eq, «negation_involutive:ensures/3»]
      simp [r₁, r₂, eq, Term.true]
      """
    )

    law(tuple_fetch_sound(tuple, index, depth, node),
      requires:
        arrows_static?(tuple, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          match?({false, _}, Descr.tuple_fetch(tuple, index)),
      ensures:
        Descr.subtype?(
          tuple,
          Descr.open_tuple(
            :lists.duplicate(index, Descr.term()) ++ [elem(Descr.tuple_fetch(tuple, index), 1)]
          )
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_fetch_sound:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the fold over the lines of the tuple field climbs the leveled classes of the node's group,
      -- as many levels as the lines and their negations bound, and the open tuple is a map over them.
      obtain ⟨⟨⟨hs, -⟩, hi⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · refine ⟨bound, fun depth' deep => ?_⟩
        have hf := requires depth' deep
        simp only [Lynx.apply_eq, «tuple_fetch_sound:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at hf
        rw [Nest.fetch_neg _ _ neg] at hf; simp at hf
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_fetch_sound canonical_node rn d canonical_tuple (by simpa using hs) i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have hf := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_fetch_sound:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at hf
      obtain ⟨res, run, rfl | rfl | ⟨e, O, rfl, rot, sub⟩⟩ := law depth' hm
      · rw [run] at hf; simp at hf
      · rw [run] at hf; simp at hf
      simp only [Lynx.apply_eq, «tuple_fetch_sound:ensures/4»]
      simp only [Elixir.Module.Types.Descr.«term/0», dup_nat, run, Lynx.Except.ok_bind]
      simp [Erlang.erlang.«element/2»]
      rw [append_list, Lynx.Except.ok_bind, rot, Lynx.Except.ok_bind, sub]
      """
    )

    law(tuple_fetch_least(tuple, index, element, depth, node),
      requires:
        arrows_static?(tuple, {depth + 1, node}) and arrows_static?(element, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and match?({false, _}, Descr.tuple_fetch(tuple, index)) and
          Descr.subtype?(
            tuple,
            Descr.open_tuple(:lists.duplicate(index, Descr.term()) ++ [element])
          ),
      ensures: Descr.subtype?(elem(Descr.tuple_fetch(tuple, index), 1), element),
      proof: ~LEAN"""
      -- The tuple nests at most `d + 1` levels and the element `d`, so the proofs run from the bound of level `d + 1`
      -- on, and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_fetch_least:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the fold over the lines of the tuple field climbs the leveled classes of the node's group,
      -- and the open tuple of the element is a map over them.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» tuple (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · refine ⟨bound, fun depth' deep => ?_⟩
        have hf := requires depth' deep
        simp only [Lynx.apply_eq, «tuple_fetch_least:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at hf
        rw [Nest.fetch_neg _ _ neg] at hf; simp at hf
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_fetch_least canonical_node rn d canonical_tuple canonical_element ht hel i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_fetch_least:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hf⟩, hsub⟩ := r
      obtain ⟨res, run, rfl | rfl | ⟨e, O, rfl, rot, sub⟩⟩ := law depth' hm
      · rw [run] at hf; simp at hf
      · rw [run] at hf; simp at hf
      simp only [Elixir.Module.Types.Descr.«term/0», pure, Except.pure, dup_nat, Lynx.Except.ok_bind] at hsub
      rw [append_list, Lynx.Except.ok_bind, rot, Lynx.Except.ok_bind] at hsub
      simp only [Lynx.apply_eq, «tuple_fetch_least:ensures/5»]
      simp [run, Erlang.erlang.«element/2», sub hsub]
      """
    )

    law(tuple_fetch_badindex(tuple, index, depth, node),
      requires:
        arrows_static?(tuple, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and
          Descr.subtype?(tuple, Descr.tuple()) and not Descr.empty?(tuple),
      ensures:
        Descr.tuple_fetch(tuple, index) == :badindex ==
          not Descr.subtype?(tuple, Descr.open_tuple(:lists.duplicate(index + 1, Descr.term()))),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_fetch_badindex:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the fetch runs over the leveled classes of the node's group.
      obtain ⟨⟨⟨⟨⟨hs, -⟩, hi⟩, hnn⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := by
        refine ⟨z.toNat, ?_⟩
        by_cases neg : z < 0
        · simp [Erlang.erlang.«>=/2», Int.isGE_compare, neg] at hnn
        · omega
      obtain ⟨K, law⟩ := Nest.g_fetch_badindex canonical_node rn d canonical_tuple (by simpa using hs) i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_fetch_badindex:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at r
      obtain ⟨⟨-, htup⟩, hne⟩ := r
      rw [show Elixir.Module.Types.Descr.«tuple/0» = .ok Nest.tupTop from rfl, Lynx.Except.ok_bind] at htup
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      have dup' : Erlang.lists.«duplicate/2» (.integer ((i : Int) + 1)) (.atom "term") =
          .ok (Lynx.Term.list (List.replicate (i + 1) (.atom "term"))) := by simpa using dup_nat (.atom "term") (i + 1)
      obtain ⟨res, O, s, run, rot, sub, ⟨rfl, rfl⟩ | ⟨rfl, e, rfl⟩⟩ := law depth' hm htup reb
      · simp only [Lynx.apply_eq, «tuple_fetch_badindex:ensures/4»]
        simp [run, Erlang.erlang.«==/2», Elixir.Module.Types.Descr.«term/0», dup', rot, sub,
          Erlang.erlang.«not/1», Lynx.Term.true, boolAtom]
      · simp only [Lynx.apply_eq, «tuple_fetch_badindex:ensures/4»]
        simp [run, Erlang.erlang.«==/2», Elixir.Module.Types.Descr.«term/0», dup', rot, sub,
          Erlang.erlang.«not/1», Lynx.Term.true, boolAtom]
      """
    )

    law(map_fetch_key_sound(map, key, depth, node),
      requires:
        arrows_static?(map, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_atom(key) and
          match?({false, _}, Descr.map_fetch_key(map, key)),
      ensures:
        Descr.subtype?(
          map,
          Descr.open_map([{key, {elem(Descr.map_fetch_key(map, key), 1), false}}])
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_fetch_key_sound:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the fold over the lines of the map field climbs the leveled classes of the node's group,
      -- as many levels as the size of the field bounds, and the open map is a map over them.
      obtain ⟨⟨⟨hs, -⟩, hi⟩, -⟩ := checked
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_fetch_key_sound canonical_node rn d canonical_map (by simpa using hs) a
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have hf := requires depth' hb
      simp only [Lynx.apply_eq, «map_fetch_key_sound:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at hf
      obtain ⟨res, run, rfl | rfl | ⟨e, O, rfl, rom, sub⟩⟩ := law depth' hm
      · rw [run] at hf; simp at hf
      · rw [run] at hf; simp at hf
      simp only [Lynx.apply_eq, «map_fetch_key_sound:ensures/4»]
      simp [run, Erlang.erlang.«element/2», rom, sub, Lynx.Term.true]
      """
    )

    law(map_fetch_key_least(map, key, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_atom(key) and match?({false, _}, Descr.map_fetch_key(map, key)) and
          Descr.subtype?(map, Descr.open_map([{key, {value, false}}])),
      ensures: Descr.subtype?(elem(Descr.map_fetch_key(map, key), 1), value),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on,
      -- and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_fetch_key_least:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the fold over the lines of the map field climbs the leveled classes of the node's group,
      -- and the open map of the value is a map over them.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_fetch_key_least canonical_node rn d canonical_map canonical_value ht hel a
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_fetch_key_least:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hf⟩, hsub⟩ := r
      obtain ⟨res, run, rfl | rfl | ⟨e, O, rfl, rom, sub⟩⟩ := law depth' hm
      · rw [run] at hf; simp at hf
      · rw [run] at hf; simp at hf
      rw [rom, Lynx.Except.ok_bind] at hsub
      simp only [Lynx.apply_eq, «map_fetch_key_least:ensures/5»]
      simp [run, Erlang.erlang.«element/2», sub hsub]
      """
    )

    law(map_fetch_key_badkey(map, key, depth, node),
      requires:
        arrows_static?(map, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_atom(key) and
          Descr.subtype?(map, Descr.open_map()) and not Descr.empty?(map),
      ensures:
        Descr.map_fetch_key(map, key) == :badkey ==
          not Descr.subtype?(map, Descr.open_map([{key, {Descr.term(), false}}])),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_fetch_key_badkey:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the fetch runs over the leveled classes of the node's group.
      obtain ⟨⟨⟨⟨hs, -⟩, hi⟩, -⟩, -⟩ := checked
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_fetch_key_badkey canonical_node rn d canonical_map (by simpa using hs) a
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_fetch_key_badkey:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at r
      obtain ⟨⟨-, hmap⟩, hne⟩ := r
      rw [show Elixir.Module.Types.Descr.«open_map/0» = .ok Nest.gMapTop from rfl, Lynx.Except.ok_bind] at hmap
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨res, O, s, run, rom, sub, ⟨rfl, rfl⟩ | ⟨rfl, e, rfl⟩⟩ := law depth' hm hmap reb
      · simp only [Lynx.apply_eq, «map_fetch_key_badkey:ensures/4»]
        simp [run, Erlang.erlang.«==/2», Elixir.Module.Types.Descr.«term/0», rom, sub,
          Erlang.erlang.«not/1», Lynx.Term.true, boolAtom]
      · simp only [Lynx.apply_eq, «map_fetch_key_badkey:ensures/4»]
        simp [run, Erlang.erlang.«==/2», Elixir.Module.Types.Descr.«term/0», rom, sub,
          Erlang.erlang.«not/1», Lynx.Term.true, boolAtom]
      """
    )

    law(map_put_fetch(map, key, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_atom(key) and not Descr.empty?(value) and
          match?({:ok, _}, Descr.map_put_key(map, key, value)),
      ensures:
        match?({false, _}, Descr.map_fetch_key(elem(Descr.map_put_key(map, key, value), 1), key)) and
          Descr.equal?(
            elem(Descr.map_fetch_key(elem(Descr.map_put_key(map, key, value), 1), key), 1),
            value
          ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_fetch:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the put is fixed at every call depth, so a second deep invariant covers it, where the fetch
      -- climbs the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_put_fetch canonical_node rn d canonical_map canonical_value ht hel a
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_fetch:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, hput⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨res, run, rfl | ⟨Y, e, rfl, fetch, eq⟩⟩ := law depth' hm reb
      · rw [run] at hput; simp at hput
      simp only [Lynx.apply_eq, «map_put_fetch:ensures/5», run, Lynx.Except.ok_bind]
      simp [Erlang.erlang.«element/2», fetch, eq, Lynx.Term.true]
      """
    )

    law(map_put_other(map, key, other, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_atom(key) and is_atom(other) and key != other and not Descr.empty?(value) and
          match?({:ok, _}, Descr.map_put_key(map, key, value)),
      ensures:
        Descr.map_fetch_key(elem(Descr.map_put_key(map, key, value), 1), other) == :badkey ==
          (Descr.map_fetch_key(map, other) == :badkey) and
          (Descr.map_fetch_key(map, other) == :badkey or
             Descr.equal?(
               elem(Descr.map_fetch_key(elem(Descr.map_put_key(map, key, value), 1), other), 1),
               elem(Descr.map_fetch_key(map, other), 1)
             )),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_other:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: the put is fixed at every call depth, so a second deep invariant covers it, where both
      -- fetches climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, hi₂⟩, hne'⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨c, rfl⟩ : ∃ c : String, other = .atom c := by
        cases other <;> simp [Erlang.erlang.«is_atom/1»] at hi₂
        exact ⟨_, rfl⟩
      have ac : a ≠ c := by
        rintro rfl
        simp [Erlang.erlang.«/=/2»] at hne'
      obtain ⟨K, law⟩ := Nest.g_put_other canonical_node rn d canonical_map canonical_value ht hel a c ac
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_other:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, hput⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨res, run, rfl | ⟨Y, rX, rY, rfl, fX, fY, ⟨rfl, rfl⟩ | ⟨eX, eY, rfl, rfl, eq⟩⟩⟩ := law depth' hm reb
      · rw [run] at hput; simp at hput
      · simp only [Lynx.apply_eq, «map_put_other:ensures/6», run, fX, Lynx.Except.ok_bind]
        simp [Erlang.erlang.«element/2», Erlang.erlang.«==/2», fY, Lynx.Term.true]
      · simp only [Lynx.apply_eq, «map_put_other:ensures/6», run, fX, Lynx.Except.ok_bind]
        simp [Erlang.erlang.«element/2», Erlang.erlang.«==/2», fY, eq, Lynx.Term.true]
      """
    )

    law(map_put_subtype(left, right, key, small, large, depth, node),
      requires:
        arrows_static?(left, {depth + 1, node}) and arrows_static?(right, {depth + 1, node}) and
          arrows_static?(small, {depth, node}) and arrows_static?(large, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_atom(key) and Descr.subtype?(left, right) and Descr.subtype?(small, large) and
          match?({:ok, _}, Descr.map_put_key(left, key, small)) and
          match?({:ok, _}, Descr.map_put_key(right, key, large)),
      ensures:
        Descr.subtype?(
          elem(Descr.map_put_key(left, key, small), 1),
          elem(Descr.map_put_key(right, key, large), 1)
        ),
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels and the values `d`, so the proofs run from the bound of level `d + 1` on,
      -- and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_subtype:requires/7», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: both puts unite the split lines of their map fields over the leveled classes of the
      -- node's group, and the results are maps over the semantic class of the levels.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hr⟩, hs⟩, hg⟩, -⟩, hi⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hl : «arrows_static?/2» left (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hl
      have hr : «arrows_static?/2» right (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hr
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_put_subtype canonical_node rn d canonical_left canonical_right canonical_small
        canonical_large hl hr hs hg a
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_subtype:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨-, hsub⟩, hsubv⟩, hputL⟩, hputR⟩ := r
      obtain ⟨resL, resR, runL, runR, rfl | rfl | ⟨YL, YR, rfl, rfl, sub⟩⟩ := law depth' hm hsub hsubv
      · rw [runL] at hputL; simp at hputL
      · rw [runR] at hputR; simp at hputR
      simp only [Lynx.apply_eq, «map_put_subtype:ensures/7»]
      simp [runL, runR, Erlang.erlang.«element/2», sub, Lynx.Term.true]
      """
    )

    law(map_put_hold(map, key, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_atom(key) and not Descr.empty?(value) and
          match?({:ok, _}, Descr.map_put_key(map, key, value)),
      ensures:
        Descr.subtype?(
          Descr.opt_intersection(map, Descr.open_map([{key, {value, false}}])),
          elem(Descr.map_put_key(map, key, value), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_hold:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the optimized intersection with the open map runs one level up the leveled classes of the
      -- node's group, and its maps already hold a value of the type at the key.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_put_hold canonical_node rn d canonical_map canonical_value ht hel a
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_hold:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨-, hput⟩ := r
      obtain ⟨res, run, rfl | ⟨Y, O, c, rfl, rom, ri, sub⟩⟩ := law depth' hm
      · rw [run] at hput; simp at hput
      simp only [Lynx.apply_eq, «map_put_hold:ensures/5»]
      simp [run, rom, ri, sub, Erlang.erlang.«element/2», Lynx.Term.true]
      """
    )

    law(map_put_idempotent(map, key, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_atom(key) and not Descr.empty?(value) and
          match?({:ok, _}, Descr.map_put_key(map, key, value)),
      ensures:
        Descr.equal?(
          elem(Descr.map_put_key(elem(Descr.map_put_key(map, key, value), 1), key, value), 1),
          elem(Descr.map_put_key(map, key, value), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_idempotent:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the put is fixed at every call depth, so a second deep invariant covers it, where the
      -- second put climbs the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_put_idempotent canonical_node rn d canonical_map canonical_value ht hel a
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_idempotent:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, hput⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨res, run, rfl | ⟨Y, Y₂, rfl, run₂, eq⟩⟩ := law depth' hm reb
      · rw [run] at hput; simp at hput
      simp only [Lynx.apply_eq, «map_put_idempotent:ensures/5», run, Lynx.Except.ok_bind]
      simp [Erlang.erlang.«element/2», run₂, eq, Lynx.Term.true]
      """
    )

    law(map_put_delete(map, key, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_atom(key) and not Descr.empty?(value) and
          match?({:ok, _}, Descr.map_put_key(map, key, value)),
      ensures:
        Descr.equal?(
          elem(
            Descr.map_update(
              elem(Descr.map_put_key(map, key, value), 1),
              Descr.atom([key]),
              :delete,
              :force,
              false
            ),
            1
          ),
          elem(Descr.map_update(map, Descr.atom([key]), :delete, :force, false), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_delete:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the put is fixed at every call depth, so a second deep invariant covers it, where both
      -- deletions climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_put_delete canonical_node rn d canonical_map canonical_value ht hel a
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_delete:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, hput⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨res, run, rfl | ⟨Y, Y₁, Y₂, rfl, run₁, run₂, eq⟩⟩ := law depth' hm reb
      · rw [run] at hput; simp at hput
      simp only [Lynx.apply_eq, «map_put_delete:ensures/5», run, Lynx.Except.ok_bind]
      rw [Nest.atom_one a]
      simp [Erlang.erlang.«element/2», run₁, run₂, eq, Lynx.Term.true]
      """
    )

    law(map_put_domain_subtype(left, right, small_key, large_key, small, large, depth, node),
      requires:
        arrows_static?(left, {depth + 1, node}) and arrows_static?(right, {depth + 1, node}) and
          arrows_static?(small_key, {depth, node}) and arrows_static?(large_key, {depth, node}) and
          arrows_static?(small, {depth, node}) and arrows_static?(large, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          Descr.subtype?(left, right) and Descr.subtype?(small_key, large_key) and
          Descr.subtype?(small, large) and
          match?({:ok, _}, Descr.map_put(left, small_key, small)) and
          match?({:ok, _}, Descr.map_put(right, large_key, large)),
      ensures:
        Descr.subtype?(
          elem(Descr.map_put(left, small_key, small), 1),
          elem(Descr.map_put(right, large_key, large), 1)
        ),
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the keys and values `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_domain_subtype:requires/8», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: the puts at the splits of the key types over the leveled classes of the node's group
      -- are monotone in the maps, the keys and the values.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hr⟩, hsk⟩, hlk⟩, hs⟩, hg⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hl : «arrows_static?/2» left (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hl
      have hr : «arrows_static?/2» right (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hr
      obtain ⟨K, law⟩ := Nest.g_dput_domain_subtype canonical_node rn d canonical_left canonical_right
        canonical_small_key canonical_large_key canonical_small canonical_large hl hr hsk hlk hs hg
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_domain_subtype:requires/8», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨-, hsub⟩, hsubk⟩, hsubv⟩, hputL⟩, hputR⟩ := r
      obtain ⟨resL, resR, runL, runR, rfl | rfl | ⟨YL, YR, rfl, rfl, sub⟩⟩ := law depth' hm hsub hsubk hsubv
      · rw [runL] at hputL; simp at hputL
      · rw [runR] at hputR; simp at hputR
      simp only [Lynx.apply_eq, «map_put_domain_subtype:ensures/8»]
      simp [runL, runR, Erlang.erlang.«element/2», sub, Lynx.Term.true]
      """
    )

    law(map_put_within(map, atom, key, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_atom(atom) and
          Descr.subtype?(Descr.atom([atom]), key) and
          match?({:ok, _}, Descr.map_put_key(map, atom, value)) and
          match?({:ok, _}, Descr.map_put(map, key, value)),
      ensures:
        Descr.subtype?(
          elem(Descr.map_put_key(map, atom, value), 1),
          elem(Descr.map_put(map, key, value), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_within:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the put at the atom is the put at the split of its single key, whose keys the split of
      -- the key type selects.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨hmp, hk⟩, hv⟩, -⟩, ha⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨s, rfl⟩ : ∃ s, atom = .atom s := by
        cases atom <;> simp [Erlang.erlang.«is_atom/1»] at ha
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_dput_within canonical_node rn d canonical_map canonical_key canonical_value hmp hk hv s
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_within:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨-, hsub⟩, hputK⟩, hput⟩ := r
      rw [Nest.atom_one, Lynx.Except.ok_bind] at hsub
      obtain ⟨res₁, res₂, run₁, run₂, rfl | rfl | ⟨Y₁, Y₂, rfl, rfl, sub⟩⟩ := law depth' hm hsub
      · rw [run₁] at hputK; simp at hputK
      · rw [run₂] at hput; simp at hput
      simp only [Lynx.apply_eq, «map_put_within:ensures/6»]
      simp [run₁, run₂, Erlang.erlang.«element/2», sub, Lynx.Term.true]
      """
    )

    law(map_put_get(map, key, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and (depth?(depth) and recursive_node?(node)) and
          not Descr.empty?(key) and
          not Descr.empty?(value) and match?({:ok, _}, Descr.map_put(map, key, value)) and
          not Descr.empty?(elem(Descr.map_put(map, key, value), 1)),
      ensures:
        Descr.subtype?(value, got(Descr.map_get(elem(Descr.map_put(map, key, value), 1), key))) and
          Descr.subtype?(
            got(Descr.map_get(elem(Descr.map_put(map, key, value), 1), key)),
            Descr.bare_union(value, got(Descr.map_get(map, key)))
          ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_get:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the put is fixed at every call depth, so a second deep invariant covers it, where the gets
      -- climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨hmp, hk⟩, hv⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨K, law⟩ := Nest.g_dput_getPK canonical_node rn d canonical_map canonical_key canonical_value hmp hk hv
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_get:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨-, hnv⟩, hput⟩, hne⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hnv; cases hnv
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hnv
      have ef : eb = .atom "false" := by
        revert hnv
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨res, run, rfl | ⟨Y, rfl, get⟩⟩ := law depth' hm reb
      · rw [run] at hput; simp at hput
      obtain ⟨ey, rey⟩ : ∃ ey, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') Y = .ok ey := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') Y with
        | error _ => simp [run, Erlang.erlang.«element/2», h] at hne
        | ok r => exact ⟨r, rfl⟩
      simp [run, Erlang.erlang.«element/2»] at hne
      rw [rey, Lynx.Except.ok_bind] at hne
      have ef : ey = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨T, resX, T₀, c, rY, rX, hX, rc, sub₁, sub₂⟩ := get rey
      have gX : «got/1» resX = .ok T₀ := by
        rcases hX with ⟨rfl, rfl⟩ | rfl
        · simp [«got/1», Elixir.Module.Types.Descr.«none/0»]
        · simp [«got/1», pure, Except.pure]
      have gY : «got/1» (.tuple #[.atom "ok", T]) = .ok T := rfl
      simp only [Lynx.apply_eq, «map_put_get:ensures/5»]
      simp [run, Erlang.erlang.«element/2», rY, gY, rX, gX, rc, sub₁, sub₂, Lynx.Term.true]
      """
    )

    law(map_put_other_atom(map, key, other, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_atom(other) and
          Descr.disjoint?(Descr.atom([other]), key) and
          match?({:ok, _}, Descr.map_put(map, key, value)) and
          not Descr.empty?(elem(Descr.map_put(map, key, value), 1)),
      ensures:
        same_fetch?(
          Descr.map_fetch_key(elem(Descr.map_put(map, key, value), 1), other),
          Descr.map_fetch_key(map, other)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_other_atom:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the put is fixed at every call depth, so a second deep invariant covers it and the key,
      -- where the split selects the keys the key type holds and both fetches climb the leveled classes of the group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨hmp, hk⟩, hv⟩, -⟩, ha⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨s, rfl⟩ : ∃ s, other = .atom s := by
        cases other <;> simp [Erlang.erlang.«is_atom/1»] at ha
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_dput_other_atomPB canonical_node rn d canonical_map canonical_key canonical_value
        hmp hk hv s
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_other_atom:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨-, hdis⟩, hput⟩, hne⟩ := r
      rw [Nest.atom_one, Lynx.Except.ok_bind] at hdis
      obtain ⟨res, run, rfl | ⟨Y, rfl, fetch⟩⟩ := law depth' hm hdis
      · rw [run] at hput; simp at hput
      obtain ⟨ey, rey⟩ : ∃ ey, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') Y = .ok ey := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') Y with
        | error _ => simp [run, Erlang.erlang.«element/2», h] at hne
        | ok r => exact ⟨r, rfl⟩
      simp [run, Erlang.erlang.«element/2»] at hne
      rw [rey, Lynx.Except.ok_bind] at hne
      have ef : ey = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨rX, rY, fX, fY, ⟨rfl, rfl⟩ | ⟨eX, eY, rfl, rfl, eq⟩⟩ := fetch rey
      · simp only [Lynx.apply_eq, «map_put_other_atom:ensures/6»]
        simp [run, Erlang.erlang.«element/2», fY, fX, «same_fetch?/2», Erlang.erlang.«==/2», Lynx.Term.true]
      · simp only [Lynx.apply_eq, «map_put_other_atom:ensures/6»]
        simp [run, Erlang.erlang.«element/2», fY, fX, «same_fetch?/2», eq, Lynx.Term.true]
      """
    )

    law(map_put_other_kind(map, key, kind, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and keys?([], [kind]) and
          Descr.disjoint?(key_type([], [kind]), key) and
          match?({:ok, _}, Descr.map_put(map, key, value)) and
          not Descr.empty?(elem(Descr.map_put(map, key, value), 1)),
      ensures:
        same_get?(
          Descr.map_get(elem(Descr.map_put(map, key, value), 1), key_type([], [kind])),
          Descr.map_get(map, key_type([], [kind]))
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_other_kind:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the put is fixed at every call depth, so a second deep invariant covers it and the key,
      -- where the split selects the keys the key type holds and both gets climb the leveled classes of the group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨hmp, hk⟩, hv⟩, -⟩, hks⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨as, ks, -, eks, -, hks'⟩ := Nest.keys_ok hks
      have eks' := Elixir.STTDescrProofsTest.list_inj eks
      subst eks'
      obtain ⟨s, ms, rfl⟩ := hks' kind (by simp)
      obtain ⟨K, KY, rKY, law⟩ := Nest.g_dput_other_kindPB canonical_node rn d canonical_map canonical_key
        canonical_value hmp hk hv s ms
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_other_kind:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨-, hdis⟩, hput⟩, hne⟩ := r
      rw [rKY depth' hm, Lynx.Except.ok_bind] at hdis
      obtain ⟨res, run, rfl | ⟨Y, rfl, get⟩⟩ := law depth' hm hdis
      · rw [run] at hput; simp at hput
      obtain ⟨ey, rey⟩ : ∃ ey, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') Y = .ok ey := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') Y with
        | error _ => simp [run, Erlang.erlang.«element/2», h] at hne
        | ok r => exact ⟨r, rfl⟩
      simp [run, Erlang.erlang.«element/2»] at hne
      rw [rey, Lynx.Except.ok_bind] at hne
      have ef : ey = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨rX, rY, gX, gY, ⟨rfl, rfl⟩ | ⟨TX, TY, rfl, rfl, eq⟩⟩ := get rey
      · simp only [Lynx.apply_eq, «map_put_other_kind:ensures/6»]
        simp [run, Erlang.erlang.«element/2», rKY depth' hm, gY, gX, «same_get?/2», Erlang.erlang.«==/2»,
          Lynx.Term.true]
      · simp only [Lynx.apply_eq, «map_put_other_kind:ensures/6»]
        simp [run, Erlang.erlang.«element/2», rKY depth' hm, gY, gX, «same_get?/2», eq, Lynx.Term.true]
      """
    )

    law(map_update_force_atoms(map, atoms, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          keys?(atoms, []) and atoms != [] and :lists.usort(atoms) == atoms and
          not Descr.empty?(value) and
          match?({:ok, _}, Descr.map_put(map, Descr.atom(atoms), value)),
      ensures:
        match?({_, _, []}, Descr.map_update(map, Descr.atom(atoms), value, :force, true)) and
          Descr.equal?(
            elem(Descr.map_update(map, Descr.atom(atoms), value, :force, true), 1),
            puts(map, atoms, value)
          ) and
          Descr.equal?(
            elem(Descr.map_update(map, Descr.atom(atoms), value, :force, true), 0),
            got(Descr.map_get(map, Descr.atom(atoms)))
          ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_force_atoms:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: forcing at the type of the atoms over the leveled classes of the node's group gives the
      -- puts at each atom, no errors, and the values `map_get/2` selects.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨hmp, hv⟩, -⟩, hks⟩, hne⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨as, ks, rfl, eks, ha, -⟩ := Nest.keys_ok hks
      obtain ⟨A, rfl⟩ := Nest.atoms_of ha
      have hA : A ≠ [] := by
        rintro rfl
        simp [Erlang.erlang.«/=/2», Lynx.Term.list] at hne
      obtain ⟨K, law⟩ := Nest.g_update_force_atomsUG canonical_node rn d canonical_map canonical_value hmp hv A hA
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_force_atoms:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨-, hput⟩ := r
      obtain ⟨Kt, rA, r₁, run₁, rfl | ⟨T, Y, Z, G, T', run₂, rZ, eq₁, runX, gX, eq₂⟩⟩ := law depth' hm
      · rw [rA, Lynx.Except.ok_bind, run₁] at hput; simp at hput
      simp only [Lynx.apply_eq, «map_update_force_atoms:ensures/5»]
      simp [rA, run₂, Erlang.erlang.«element/2», rZ, eq₁, runX, gX, eq₂, Lynx.Term.true]
      """
    )

    law(map_update_missing_atoms(map, atoms, value, mode, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          keys?(atoms, []) and atoms != [] and :lists.usort(atoms) == atoms and
          not Descr.empty?(value) and
          mode in [:keep, :reject] and
          match?({:ok, _}, Descr.map_put(map, Descr.atom(atoms), value)),
      ensures:
        case Descr.map_update(map, Descr.atom(atoms), value, mode, true) do
          {:error, errors} ->
            length(lacking(map, atoms)) == length(atoms) and
              permutation?(errors, lacking(map, atoms))

          {old, descr, errors} ->
            length(lacking(map, atoms)) < length(atoms) and
              permutation?(errors, lacking(map, atoms)) and
              Descr.equal?(old, got(Descr.map_get(map, Descr.atom(atoms)))) and
              Descr.equal?(descr, updated(map, atoms, value, mode))

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the value `d`.
      classical
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_missing_atoms:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.1.2
      -- Any recursive node: updating at the type of the atoms over the leveled classes of the node's group gives the
      -- errors `lacking/2` lists, and when some atom no map lacks, the values `map_get/2` selects and the maps
      -- `updated/4` gives.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmp, hv⟩, -⟩, hks⟩, hne⟩, hus⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨as, ks, rfl, eks, ha, -⟩ := Nest.keys_ok hks
      obtain ⟨A, rfl⟩ := Nest.atoms_of ha
      have hA : A ≠ [] := by
        rintro rfl
        simp [Erlang.erlang.«/=/2», Lynx.Term.list] at hne
      have ndA : A.Nodup := by
        obtain ⟨R, rR, sR, mR⟩ := Nest.usort_atoms (A.map Lynx.Term.atom) ha
        rw [rR, Lynx.Except.ok_bind, Nest.eqq_val] at hus
        obtain ⟨R', rfl⟩ := Nest.atoms_of fun r mr => ha r ((mR r).mp mr)
        have ce : Lynx.Term.compare (Lynx.Term.fuel (Lynx.Term.list (R'.map Lynx.Term.atom))
            (Lynx.Term.list (A.map Lynx.Term.atom))) (Lynx.Term.list (R'.map Lynx.Term.atom))
            (Lynx.Term.list (A.map Lynx.Term.atom)) = .eq := by
          cases h : Lynx.Term.compare (Lynx.Term.fuel (Lynx.Term.list (R'.map Lynx.Term.atom))
              (Lynx.Term.list (A.map Lynx.Term.atom))) (Lynx.Term.list (R'.map Lynx.Term.atom))
              (Lynx.Term.list (A.map Lynx.Term.atom)) <;> simp_all [boolAtom]
        obtain rfl := Nest.atoms_compare_eq R' A ce
        have := List.pairwise_map.mp sR
        exact this.imp fun {a b} h e => by subst e; simp at h
      obtain ⟨K, law⟩ := Nest.g_update_missing_atomsMA canonical_node rn d canonical_map canonical_value hmp hv A hA
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_missing_atoms:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨-, hnv⟩, hmode⟩, hput⟩ := r
      obtain ⟨keep, rfl⟩ : ∃ keep, mode = Nest.modeT keep := by
        by_cases h : mode = .atom "keep"
        · exact ⟨true, by simp [h, Nest.modeT]⟩
        · by_cases h' : mode = .atom "reject"
          · exact ⟨false, by simp [h', Nest.modeT]⟩
          · simp [Lynx.Term.isMember, h, h'] at hmode
      have hne' : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
          value = .ok (.atom "false") := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            value with
        | error e => rw [h] at hnv; simp at hnv
        | ok x =>
          rw [h] at hnv
          simp only [Lynx.Except.ok_bind] at hnv
          by_cases hx : x = .atom "false"
          · rw [hx]
          · by_cases hx' : x = .atom "true"
            · subst hx'; simp [Erlang.erlang.«not/1»] at hnv
            · simp [Erlang.erlang.«not/1»] at hnv
      obtain ⟨Kt, rA, rk, ndk, mem, r₁, run₁, rfl | ⟨lk, rL, upd⟩⟩ := law depth' hm
      · rw [rA, Lynx.Except.ok_bind, run₁] at hput; simp at hput
      obtain ⟨r, runU, ⟨rfl, all⟩ | ⟨T, Y, G, T', U, rfl, ⟨a₀, ma₀, la₀⟩, runX, gX, eq₂, rU, eq₁⟩⟩ := upd keep hne'
      all_goals
        have perm : rk.Perm A := (List.perm_ext_iff_of_nodup ndk ndA).mpr mem
        have pE : «permutation?/2» (Nest.errsKU rk lk)
            (Lynx.Term.list ((A.filter lk).map fun a => Lynx.Term.tuple #[.atom "badkey", .atom a])) =
              .ok (.atom "true") :=
          Nest.permutation_true (((List.reverse_perm _).trans (perm.filter lk)).map _)
        have lenE : (A.filter lk).length = A.length ↔ ∀ a ∈ A, lk a = Bool.true := List.length_filter_eq_length_iff
        simp only [Lynx.apply_eq, «map_update_missing_atoms:ensures/6»]
      · simp [rA, runU, rL, length_list, Erlang.erlang.«==/2», lenE.mpr all, pE, Lynx.Term.true,
          Lynx.Except.andAlso]
      · have lt : (A.filter lk).length < A.length := by
          have := List.length_filter_le lk A
          have ne : (A.filter lk).length ≠ A.length := fun e => by rw [lenE.mp e a₀ ma₀] at la₀; cases la₀
          omega
        have ltc : compare ((A.filter lk).length : Int) (A.length : Int) = .lt :=
          Int.compare_eq_lt.mpr (by exact_mod_cast lt)
        simp [rA, runU, rL, length_list, Erlang.erlang.«</2», ltc, pE, runX, gX, eq₂, rU, eq₁, Lynx.Term.true,
          Lynx.Except.andAlso]
      """
    )

    law(map_update_force_put(map, key, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and not Descr.empty?(value) and
          match?({:ok, _}, Descr.map_put(map, key, value)),
      ensures:
        case Descr.map_update(map, key, value, :force, true) do
          {_, descr, _} -> Descr.equal?(descr, elem(Descr.map_put(map, key, value), 1))
          {:error, _} -> Descr.empty?(elem(Descr.map_put(map, key, value), 1))
          _ -> false
        end,
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_force_put:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the forced update at the split of the key type over the leveled classes of the node's
      -- group gives the maps of the put, or an error when the put gives no map.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨hmp, hk⟩, hv⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨K, law⟩ := Nest.g_update_force_putUG canonical_node rn d canonical_map canonical_key canonical_value
        hmp hk hv
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_force_put:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨-, hput⟩ := r
      obtain ⟨r₁, run₁, rfl | ⟨r₂, run₂, ⟨rfl, er, rfl⟩ | ⟨Y, T, er, rfl, rfl⟩⟩⟩ := law depth' hm
      · rw [run₁] at hput; simp at hput
      · simp only [Lynx.apply_eq, «map_update_force_put:ensures/5»]
        simp [run₁, run₂, Erlang.erlang.«element/2», empty_none, Lynx.Term.true]
      · simp only [Lynx.apply_eq, «map_update_force_put:ensures/5»]
        simp [run₁, run₂, Erlang.erlang.«element/2», Elixir.Module.Types.Descr.«equal?/2», Erlang.erlang.«==/2»,
          Lynx.Term.true, Lynx.Except.orElse]
      """
    )

    law(map_update_old(map, key, value, mode, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          not Descr.empty?(value) and
          match?({_, _, _}, Descr.map_update(map, key, value, mode, true)),
      ensures:
        Descr.equal?(
          elem(Descr.map_update(map, key, value, mode, true), 0),
          got(Descr.map_get(map, key))
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_old:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the update at the split of the key type over the leveled classes of the node's group
      -- returns as old values those `map_get/2` selects.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨hmp, hk⟩, hv⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨K, law⟩ := Nest.g_update_oldUG canonical_node rn d canonical_map canonical_key canonical_value hmp hk hv
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_old:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨-, hmode⟩, hne⟩, hupd⟩ := r
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      have hne' : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
          value = .ok (.atom "false") := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            value with
        | error e => rw [h] at hne; simp at hne
        | ok x =>
          rw [h] at hne
          simp only [Lynx.Except.ok_bind] at hne
          by_cases hx : x = .atom "false"
          · rw [hx]
          · by_cases hx' : x = .atom "true"
            · subst hx'; simp [Erlang.erlang.«not/1»] at hne
            · simp [Erlang.erlang.«not/1»] at hne
      cases hr : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
          map key value mode (.atom "true") with
      | error e => rw [hr] at hupd; simp at hupd
      | ok r =>
        rw [hr] at hupd
        obtain ⟨T, Y, er, rfl⟩ : ∃ T Y er, r = .tuple #[T, Y, er] := by
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · exact ⟨_, _, _, rfl⟩
          · simp at hupd
        obtain ⟨G, T', runG, gG, eq⟩ := law depth' hm mode mt hne' T Y er hr
        simp only [Lynx.apply_eq, «map_update_old:ensures/6»]
        simp [hr, Erlang.erlang.«element/2», runG, gG, eq, Lynx.Term.true]
      """
    )

    law(map_update_within(map, atom, key, value, mode, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          is_atom(atom) and Descr.subtype?(Descr.atom([atom]), key) and not Descr.empty?(value) and
          match?({_, _, _}, Descr.map_update(map, Descr.atom([atom]), value, mode, true)) and
          match?({_, _, _}, Descr.map_update(map, key, value, mode, true)),
      ensures:
        Descr.subtype?(
          elem(Descr.map_update(map, Descr.atom([atom]), value, mode, true), 1),
          elem(Descr.map_update(map, key, value, mode, true), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_within:requires/7», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.1.2
      -- Any recursive node: both updates run on the group's levels, and the update at the atom gives fewer maps.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmp, hk⟩, hv⟩, -⟩, -⟩, ha⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨s, rfl⟩ : ∃ s, atom = .atom s := by
        cases atom <;> simp [Erlang.erlang.«is_atom/1»] at ha
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_update_withinBW canonical_node rn d canonical_map canonical_key canonical_value hmp hk hv s
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_within:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hmode⟩, -⟩, hsub⟩, hne⟩, hupdL⟩, hupdR⟩ := r
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      rw [Nest.atom_one, Lynx.Except.ok_bind] at hsub hupdL
      obtain ⟨T₁, Y₁, e₁, run₁⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map (Nest.atomT s) value mode (.atom "true") =
          .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map (Nest.atomT s) value mode (.atom "true") with
        | error e => rw [h] at hupdL; simp at hupdL
        | ok r =>
          rw [h] at hupdL
          simp only [Lynx.Except.ok_bind] at hupdL
          split at hupdL
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdL
      obtain ⟨T₂, Y₂, e₂, run₂⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key value mode (.atom "true") =
          .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key value mode (.atom "true") with
        | error e => rw [h] at hupdR; simp at hupdR
        | ok r =>
          rw [h] at hupdR
          simp only [Lynx.Except.ok_bind] at hupdR
          split at hupdR
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdR
      have subE := law depth' hm mode mt hsub reb T₁ Y₁ e₁ T₂ Y₂ e₂ run₁ run₂
      simp only [Lynx.apply_eq, «map_update_within:ensures/7»]
      rw [Nest.atom_one, Lynx.Except.ok_bind, run₁]
      simp [run₂, Erlang.erlang.«element/2», subE, Lynx.Term.true]
      """
    )

    law(map_update_subtype(left, right, small_key, large_key, small, large, mode, depth, node),
      requires:
        arrows_static?(left, {depth + 1, node}) and arrows_static?(right, {depth + 1, node}) and
          arrows_static?(small_key, {depth, node}) and arrows_static?(large_key, {depth, node}) and
          arrows_static?(small, {depth, node}) and arrows_static?(large, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and Descr.subtype?(left, right) and
          Descr.subtype?(small_key, large_key) and Descr.subtype?(small, large) and
          not Descr.empty?(small) and
          match?({_, _, _}, Descr.map_update(left, small_key, small, mode, true)) and
          match?({_, _, _}, Descr.map_update(right, large_key, large, mode, true)),
      ensures:
        Descr.subtype?(
          elem(Descr.map_update(left, small_key, small, mode, true), 1),
          elem(Descr.map_update(right, large_key, large, mode, true), 1)
        ),
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the keys and values `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_subtype:requires/9», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.1.1.2
      -- Any recursive node: both updates run on the group's levels, and are monotone.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hr⟩, hsk⟩, hlk⟩, hs⟩, hg⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hl : «arrows_static?/2» left (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hl
      have hr : «arrows_static?/2» right (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hr
      obtain ⟨K, law⟩ := Nest.g_update_subtypeBW canonical_node rn d canonical_left canonical_right
        canonical_small_key canonical_large_key canonical_small canonical_large hl hr hsk hlk hs hg
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_subtype:requires/9», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hmode⟩, hsub⟩, hsubk⟩, hsubv⟩, hne⟩, hupdL⟩, hupdR⟩ := r
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') small = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') small with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨T₁, Y₁, e₁, run₁⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') left small_key small mode (.atom "true") =
          .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            left small_key small mode (.atom "true") with
        | error e => rw [h] at hupdL; simp at hupdL
        | ok r =>
          rw [h] at hupdL
          simp only [Lynx.Except.ok_bind] at hupdL
          split at hupdL
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdL
      obtain ⟨T₂, Y₂, e₂, run₂⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') right large_key large mode (.atom "true") =
          .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            right large_key large mode (.atom "true") with
        | error e => rw [h] at hupdR; simp at hupdR
        | ok r =>
          rw [h] at hupdR
          simp only [Lynx.Except.ok_bind] at hupdR
          split at hupdR
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdR
      have subE := law depth' hm mode mt hsub hsubk hsubv reb T₁ Y₁ e₁ T₂ Y₂ e₂ run₁ run₂
      simp only [Lynx.apply_eq, «map_update_subtype:ensures/9»]
      simp [run₁, run₂, Erlang.erlang.«element/2», subE, Lynx.Term.true]
      """
    )

    law(map_delete_within(map, atom, key, mode, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and is_atom(atom) and
          Descr.subtype?(Descr.atom([atom]), key) and
          match?({_, _, _}, Descr.map_update(map, Descr.atom([atom]), :delete, mode, true)) and
          match?({_, _, _}, Descr.map_update(map, key, :delete, mode, true)),
      ensures:
        Descr.subtype?(
          elem(Descr.map_update(map, Descr.atom([atom]), :delete, mode, true), 1),
          elem(Descr.map_update(map, key, :delete, mode, true), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_delete_within:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: both deletions run on the group's levels, and the one at the atom gives fewer maps.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨hmp, hk⟩, -⟩, -⟩, ha⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨s, rfl⟩ : ∃ s, atom = .atom s := by
        cases atom <;> simp [Erlang.erlang.«is_atom/1»] at ha
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_delete_withinBW canonical_node rn d canonical_map canonical_key hmp hk s
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_delete_within:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hmode⟩, -⟩, hsub⟩, hupdL⟩, hupdR⟩ := r
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      rw [Nest.atom_one, Lynx.Except.ok_bind] at hsub hupdL
      obtain ⟨T₁, Y₁, e₁, run₁⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map (Nest.atomT s) (.atom "delete") mode (.atom "true") =
          .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map (Nest.atomT s) (.atom "delete") mode (.atom "true") with
        | error e => rw [h] at hupdL; simp at hupdL
        | ok r =>
          rw [h] at hupdL
          simp only [Lynx.Except.ok_bind] at hupdL
          split at hupdL
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdL
      obtain ⟨T₂, Y₂, e₂, run₂⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key (.atom "delete") mode (.atom "true") =
          .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key (.atom "delete") mode (.atom "true") with
        | error e => rw [h] at hupdR; simp at hupdR
        | ok r =>
          rw [h] at hupdR
          simp only [Lynx.Except.ok_bind] at hupdR
          split at hupdR
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdR
      have subE := law depth' hm mode mt hsub T₁ Y₁ e₁ T₂ Y₂ e₂ run₁ run₂
      simp only [Lynx.apply_eq, «map_delete_within:ensures/6»]
      rw [Nest.atom_one, Lynx.Except.ok_bind, run₁]
      simp [run₂, Erlang.erlang.«element/2», subE, Lynx.Term.true]
      """
    )

    law(map_delete_subtype(left, right, small_key, large_key, mode, depth, node),
      requires:
        arrows_static?(left, {depth + 1, node}) and arrows_static?(right, {depth + 1, node}) and
          arrows_static?(small_key, {depth, node}) and arrows_static?(large_key, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and Descr.subtype?(left, right) and
          Descr.subtype?(small_key, large_key) and
          match?({_, _, _}, Descr.map_update(left, small_key, :delete, mode, true)) and
          match?({_, _, _}, Descr.map_update(right, large_key, :delete, mode, true)),
      ensures:
        Descr.subtype?(
          elem(Descr.map_update(left, small_key, :delete, mode, true), 1),
          elem(Descr.map_update(right, large_key, :delete, mode, true), 1)
        ),
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the keys `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_delete_subtype:requires/7», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: both deletions run on the group's levels, and are monotone.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hr⟩, hsk⟩, hlk⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hl : «arrows_static?/2» left (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hl
      have hr : «arrows_static?/2» right (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hr
      obtain ⟨K, law⟩ := Nest.g_delete_subtypeBW canonical_node rn d canonical_left canonical_right
        canonical_small_key canonical_large_key hl hr hsk hlk
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_delete_subtype:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hmode⟩, hsub⟩, hsubk⟩, hupdL⟩, hupdR⟩ := r
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨T₁, Y₁, e₁, run₁⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') left small_key (.atom "delete") mode (.atom "true") =
          .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            left small_key (.atom "delete") mode (.atom "true") with
        | error e => rw [h] at hupdL; simp at hupdL
        | ok r =>
          rw [h] at hupdL
          simp only [Lynx.Except.ok_bind] at hupdL
          split at hupdL
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdL
      obtain ⟨T₂, Y₂, e₂, run₂⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') right large_key (.atom "delete") mode (.atom "true") =
          .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            right large_key (.atom "delete") mode (.atom "true") with
        | error e => rw [h] at hupdR; simp at hupdR
        | ok r =>
          rw [h] at hupdR
          simp only [Lynx.Except.ok_bind] at hupdR
          split at hupdR
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdR
      have subE := law depth' hm mode mt hsub hsubk T₁ Y₁ e₁ T₂ Y₂ e₂ run₁ run₂
      simp only [Lynx.apply_eq, «map_delete_subtype:ensures/7»]
      simp [run₁, run₂, Erlang.erlang.«element/2», subE, Lynx.Term.true]
      """
    )

    law(map_delete_old(map, key, mode, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          match?({_, _, _}, Descr.map_update(map, key, :delete, mode, true)),
      ensures:
        Descr.equal?(
          elem(Descr.map_update(map, key, :delete, mode, true), 0),
          got(Descr.map_get(map, key))
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_delete_old:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the old values of a successful deletion are the values `map_get/2` selects.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨hmp, hk⟩, -⟩, hmode⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨md, rfl, hmd⟩ : ∃ md, mode = .atom md ∧ (md = "force" ∨ md = "keep" ∨ md = "reject") := by
        by_cases h : mode = .atom "force"
        · exact ⟨_, h, Or.inl rfl⟩
        by_cases h' : mode = .atom "keep"
        · exact ⟨_, h', Or.inr (Or.inl rfl)⟩
        by_cases h'' : mode = .atom "reject"
        · exact ⟨_, h'', Or.inr (Or.inr rfl)⟩
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨K, law⟩ := Nest.g_deleteOldDG canonical_node rn d canonical_map canonical_key hmp hk md hmd
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_delete_old:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨-, hupd⟩ := r
      obtain ⟨T, Y, e, runU⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key (.atom "delete") (.atom md) (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      obtain ⟨G, T', runG, gG, eqT⟩ := law depth' hm T Y e runU
      simp only [Lynx.apply_eq, «map_delete_old:ensures/5»]
      simp [runU, Erlang.erlang.«element/2», runG, gG, eqT, Lynx.Term.true]
      """
    )

    law(map_put_gradual_atom(map, atom, key, value, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          arrows_gradual?(value, {depth, node}) and (depth?(depth) and recursive_node?(node)) and is_atom(atom) and
          Descr.subtype?(Descr.atom([atom]), Descr.upper_bound(key)) and
          match?(
            {:ok, _},
            Descr.map_put_key(Descr.upper_bound(map), atom, Descr.upper_bound(value))
          ) and
          match?({:ok, _}, Descr.map_put(map, key, value)),
      ensures:
        Descr.subtype?(
          elem(Descr.map_put_key(Descr.upper_bound(map), atom, Descr.upper_bound(value)), 1),
          Descr.upper_bound(elem(Descr.map_put(map, key, value), 1))
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_gradual_atom:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the atom selects a split of the key type's split, and a second deep invariant covers the
      -- updates at both, where the dynamic update at the atom holds in the dynamic update at the key type.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have ha := checked.1.1.1.2
      obtain ⟨a, rfl⟩ : ∃ a, atom = .atom a := by
        cases atom <;> simp [Erlang.erlang.«is_atom/1»] at ha
        exact ⟨_, rfl⟩
      have hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map
          (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") :=
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_gradual_atom:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.1.1.1.1⟩
      have hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) key
          (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") :=
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_gradual_atom:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.1.1.1.2⟩
      have hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) value
          (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") :=
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_gradual_atom:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.1.1.2⟩
      have ubM := Nest.ub_gradPA canonical_node rn canonical_map hG
      have ubK := Nest.ub_gradPA canonical_node rn canonical_key hGk
      have ubV := Nest.ub_gradPA canonical_node rn canonical_value hGv
      obtain ⟨K, law⟩ := Nest.g_put_gradual_atomPA canonical_node rn d canonical_map canonical_key canonical_value
        hG hGk hGv (s := a) ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_gradual_atom:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          have h := r.1.1.2
          rwa [Nest.atom_one, Lynx.Except.ok_bind, ubK, Lynx.Except.ok_bind] at h⟩
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_gradual_atom:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hputK⟩, hput⟩ := r
      rw [ubM, Lynx.Except.ok_bind, ubV, Lynx.Except.ok_bind] at hputK
      obtain ⟨R₁, run₁⟩ : ∃ R₁, Elixir.Module.Types.Descr.«map_put_key/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') (Nest.upper map) (.atom a) (Nest.upper value) =
            .ok (.tuple #[.atom "ok", R₁]) := by
        cases h : Elixir.Module.Types.Descr.«map_put_key/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            (Nest.upper map) (.atom a) (Nest.upper value) with
        | error _ => rw [h] at hputK; cases hputK
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hputK
          split at hputK
          · rename_i x; exact ⟨x, rfl⟩
          · simp at hputK
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«map_put/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key value = .ok (.tuple #[.atom "ok", R]) := by
        cases h : Elixir.Module.Types.Descr.«map_put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key value with
        | error _ => rw [h] at hput; cases hput
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hput
          split at hput
          · rename_i x; exact ⟨x, rfl⟩
          · simp at hput
      obtain ⟨u, hu, sub⟩ := law depth' hm R₁ R run₁ run
      simp only [Lynx.apply_eq, «map_put_gradual_atom:ensures/6»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
        at run₁ run
      simp [ubM, ubV, run₁, run, Erlang.erlang.«element/2», hu, sub, Lynx.Term.true]
      """
    )

    law(map_put_gradual_upper(map, key, value, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          arrows_gradual?(value, {depth, node}) and (depth?(depth) and recursive_node?(node)) and
          match?({:ok, _}, Descr.map_put(map, key, value)) and
          match?(
            {:ok, _},
            Descr.map_put(
              Descr.upper_bound(map),
              Descr.upper_bound(key),
              Descr.upper_bound(value)
            )
          ),
      ensures:
        Descr.subtype?(
          Descr.upper_bound(elem(Descr.map_put(map, key, value), 1)),
          elem(
            Descr.map_put(
              Descr.upper_bound(map),
              Descr.upper_bound(key),
              Descr.upper_bound(value)
            ),
            1
          )
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_gradual_upper:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the key and its upper bound split into static splits, the first selecting the keys of
      -- the second, and a second deep invariant covers the updates at both, where the dynamic update at the key holds
      -- the update at its upper bound.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨K, law⟩ := Nest.g_put_gradual_upperGK canonical_node rn d canonical_map canonical_key canonical_value
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_gradual_upper:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.1.1⟩
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_gradual_upper:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.1.2⟩
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_gradual_upper:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.2⟩
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_gradual_upper:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hput⟩, hputU⟩ := r
      obtain ⟨res, run, rfl | ⟨R, rfl, u, um, uk, uv, r', hu, hum, huk, huv, hr, rfl | ⟨Y, rfl, sub⟩⟩⟩ := law depth' hm
      · rw [run] at hput; simp at hput
      · simp [hum, huk, huv, hr] at hputU
      simp only [Lynx.apply_eq, «map_put_gradual_upper:ensures/5»]
      simp [run, Erlang.erlang.«element/2», hu, hum, huk, huv, hr, sub, Lynx.Term.true]
      """
    )

    law(map_update_gradual_upper(map, key, value, mode, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          arrows_gradual?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          not Descr.empty?(value) and
          match?({_, _, _}, Descr.map_update(map, key, value, mode, true)) and
          match?(
            {_, _, _},
            Descr.map_update(
              Descr.upper_bound(map),
              Descr.upper_bound(key),
              Descr.upper_bound(value),
              mode,
              true
            )
          ),
      ensures:
        Descr.subtype?(
          Descr.upper_bound(elem(Descr.map_update(map, key, value, mode, true), 1)),
          elem(
            Descr.map_update(
              Descr.upper_bound(map),
              Descr.upper_bound(key),
              Descr.upper_bound(value),
              mode,
              true
            ),
            1
          )
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_gradual_upper:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: forced updates read the puts of the key's split, kept and rejected ones the static
      -- splits it selects, and the upper bound of the update unites the updates of both parts at the levels.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map
          (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := ⟨bound, fun m hm => by
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_update_gradual_upper:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        simpa using r.1.1.1.1.1.1.1⟩
      have hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) key
          (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") := ⟨bound, fun m hm => by
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_update_gradual_upper:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        simpa using r.1.1.1.1.1.1.2⟩
      have hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) value
          (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") := ⟨bound, fun m hm => by
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_update_gradual_upper:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        simpa using r.1.1.1.1.1.2⟩
      have ubM := Nest.ub_lawUK canonical_node rn canonical_map hG
      have ubK := Nest.ub_lawUK canonical_node rn canonical_key hGk
      have ubV := Nest.ub_lawUK canonical_node rn canonical_value hGv
      obtain ⟨K, law⟩ := Nest.g_update_gradual_upperUL canonical_node rn d canonical_map canonical_key
        canonical_value hG hGk hGv
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_gradual_upper:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨-, hmode⟩, hne⟩, hupd⟩, hupdU⟩ := r
      have hne' : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
          value = .ok (.atom "false") := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            value with
        | error e => rw [h] at hne; simp at hne
        | ok b =>
          rw [h] at hne
          simp only [Lynx.Except.ok_bind] at hne
          unfold Erlang.erlang.«not/1» at hne
          split at hne <;> simp_all
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨md, hmd, rfl⟩ : ∃ md, Nest.Mode md ∧ mode = .atom md := by
        rcases mt with rfl | rfl | rfl
        · exact ⟨"force", Or.inl rfl, rfl⟩
        · exact ⟨"keep", Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨"reject", Or.inr (Or.inr rfl), rfl⟩
      obtain ⟨T, R, er, run⟩ : ∃ T R er, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key value (.atom md)
            (.atom "true") = .ok (.tuple #[T, R, er]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key value (.atom md) (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      rw [ubM, ubK, ubV] at hupdU
      simp only [Lynx.Except.ok_bind] at hupdU
      obtain ⟨T', R', er', runU⟩ : ∃ T' R' er', Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') (Nest.upper map) (Nest.upper key)
            (Nest.upper value) (.atom md) (.atom "true") = .ok (.tuple #[T', R', er']) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            (Nest.upper map) (Nest.upper key) (Nest.upper value) (.atom md) (.atom "true") with
        | error e => rw [h] at hupdU; simp at hupdU
        | ok r =>
          rw [h] at hupdU
          simp only [Lynx.Except.ok_bind] at hupdU
          split at hupdU
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdU
      obtain ⟨u, hu, sub⟩ := law depth' hm md hmd hne' run runU
      simp only [Lynx.apply_eq, «map_update_gradual_upper:ensures/6»]
      simp [run, Erlang.erlang.«element/2», hu, ubM, ubK, ubV, runU, sub, Lynx.Term.true]
      """
    )

    law(map_delete_gradual_upper(map, key, mode, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          match?({_, _, _}, Descr.map_update(map, key, :delete, mode, true)) and
          match?(
            {_, _, _},
            Descr.map_update(Descr.upper_bound(map), Descr.upper_bound(key), :delete, mode, true)
          ),
      ensures:
        Descr.subtype?(
          Descr.upper_bound(elem(Descr.map_update(map, key, :delete, mode, true), 1)),
          elem(
            Descr.map_update(Descr.upper_bound(map), Descr.upper_bound(key), :delete, mode, true),
            1
          )
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_delete_gradual_upper:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the key's split reads as a static split selecting keys of its upper bound's split, and
      -- the upper bound of the deletion unites the deletions of both parts, at map fields of the levels.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map
          (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := ⟨bound, fun m hm => by
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_delete_gradual_upper:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        simpa using r.1.1.1.1.1⟩
      have hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) key
          (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") := ⟨bound, fun m hm => by
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_delete_gradual_upper:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        simpa using r.1.1.1.1.2⟩
      have ubM := Nest.ub_lawUK canonical_node rn canonical_map hG
      have ubK := Nest.ub_lawUK canonical_node rn canonical_key hGk
      obtain ⟨K, law⟩ := Nest.g_delete_gradual_upperUK canonical_node rn d canonical_map canonical_key hG hGk
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_delete_gradual_upper:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨-, hmode⟩, hupd⟩, hupdU⟩ := r
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨md, hmd, rfl⟩ : ∃ md, Nest.Mode md ∧ mode = .atom md := by
        rcases mt with rfl | rfl | rfl
        · exact ⟨"force", Or.inl rfl, rfl⟩
        · exact ⟨"keep", Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨"reject", Or.inr (Or.inr rfl), rfl⟩
      obtain ⟨T, R, er, run⟩ : ∃ T R er, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key (.atom "delete") (.atom md)
            (.atom "true") = .ok (.tuple #[T, R, er]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key (.atom "delete") (.atom md) (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      rw [ubM, ubK] at hupdU
      simp only [Lynx.Except.ok_bind] at hupdU
      obtain ⟨T', R', er', runU⟩ : ∃ T' R' er', Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') (Nest.upper map) (Nest.upper key)
            (.atom "delete") (.atom md) (.atom "true") = .ok (.tuple #[T', R', er']) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            (Nest.upper map) (Nest.upper key) (.atom "delete") (.atom md) (.atom "true") with
        | error e => rw [h] at hupdU; simp at hupdU
        | ok r =>
          rw [h] at hupdU
          simp only [Lynx.Except.ok_bind] at hupdU
          split at hupdU
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdU
      obtain ⟨u, hu, sub⟩ := law depth' hm md hmd run runU
      simp only [Lynx.apply_eq, «map_delete_gradual_upper:ensures/5»]
      simp [run, Erlang.erlang.«element/2», hu, ubM, ubK, runU, sub, Lynx.Term.true]
      """
    )

    law(map_update_lower_static(map, key, value, mode, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          not Descr.empty?(value) and
          match?({_, _, _}, Descr.map_update(map, key, value, mode, true)) and
          match?({_, _, _}, Descr.map_update(Descr.lower_bound(map), key, value, mode, true)),
      ensures:
        Descr.equal?(
          Descr.lower_bound(elem(Descr.map_update(map, key, value, mode, true), 1)),
          elem(Descr.map_update(Descr.lower_bound(map), key, value, mode, true), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_lower_static:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the update of a gradual map of the group has the update of its lower bound as lower bound.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨-, hk⟩, hv⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := checked
      obtain ⟨K, law⟩ := Nest.g_update_lowerGU canonical_node rn d canonical_map canonical_key canonical_value hk hv
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_lower_static:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hmode⟩, hne⟩, hupd⟩, hupdL⟩ := r
      have hg : «arrows_gradual?/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map
          (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by simpa using hg
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨T, R, er, run⟩ : ∃ T R er, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key value mode (.atom "true") =
          .ok (.tuple #[T, R, er]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key value mode (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      obtain ⟨l, hl⟩ : ∃ l, Elixir.Module.Types.Descr.«lower_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map = .ok l := by
        cases h : Elixir.Module.Types.Descr.«lower_bound/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map with
        | error e => rw [h] at hupdL; simp at hupdL
        | ok l => exact ⟨l, rfl⟩
      rw [hl, Lynx.Except.ok_bind] at hupdL
      obtain ⟨T', Y, er', runL⟩ : ∃ T Y er, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') l key value mode (.atom "true") =
          .ok (.tuple #[T, Y, er]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            l key value mode (.atom "true") with
        | error e => rw [h] at hupdL; simp at hupdL
        | ok r =>
          rw [h] at hupdL
          simp only [Lynx.Except.ok_bind] at hupdL
          split at hupdL
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdL
      obtain ⟨R₀, lb, eq⟩ := law depth' hm hg mode mt reb T R er l T' Y er' run hl runL
      simp only [Lynx.apply_eq, «map_update_lower_static:ensures/6»]
      simp [run, hl, runL, Erlang.erlang.«element/2», lb, eq, Lynx.Term.true]
      """
    )

    law(map_delete_lower_static(map, key, mode, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          match?({_, _, _}, Descr.map_update(map, key, :delete, mode, true)) and
          match?({_, _, _}, Descr.map_update(Descr.lower_bound(map), key, :delete, mode, true)),
      ensures:
        Descr.equal?(
          Descr.lower_bound(elem(Descr.map_update(map, key, :delete, mode, true), 1)),
          elem(Descr.map_update(Descr.lower_bound(map), key, :delete, mode, true), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_delete_lower_static:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: deleting from a gradual map of the group has the deletion from its lower bound as lower
      -- bound.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨-, hk⟩, -⟩, -⟩, -⟩, -⟩ := checked
      obtain ⟨K, law⟩ := Nest.g_delete_lowerGU canonical_node rn d canonical_map canonical_key hk
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_delete_lower_static:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, hmode⟩, hupd⟩, hupdL⟩ := r
      have hg : «arrows_gradual?/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map
          (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by simpa using hg
      obtain ⟨md, hmd, rfl⟩ : ∃ md, Nest.Mode md ∧ mode = .atom md := by
        by_cases h : mode = .atom "force"
        · exact ⟨"force", Or.inl rfl, h⟩
        by_cases h' : mode = .atom "keep"
        · exact ⟨"keep", Or.inr (Or.inl rfl), h'⟩
        by_cases h'' : mode = .atom "reject"
        · exact ⟨"reject", Or.inr (Or.inr rfl), h''⟩
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨T, R, er, run⟩ : ∃ T R er, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key (.atom "delete") (.atom md)
            (.atom "true") = .ok (.tuple #[T, R, er]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key (.atom "delete") (.atom md) (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      obtain ⟨l, hl⟩ : ∃ l, Elixir.Module.Types.Descr.«lower_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map = .ok l := by
        cases h : Elixir.Module.Types.Descr.«lower_bound/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map with
        | error e => rw [h] at hupdL; simp at hupdL
        | ok l => exact ⟨l, rfl⟩
      rw [hl, Lynx.Except.ok_bind] at hupdL
      obtain ⟨T', Y, er', runL⟩ : ∃ T Y er, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') l key (.atom "delete") (.atom md) (.atom "true") =
          .ok (.tuple #[T, Y, er]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            l key (.atom "delete") (.atom md) (.atom "true") with
        | error e => rw [h] at hupdL; simp at hupdL
        | ok r =>
          rw [h] at hupdL
          simp only [Lynx.Except.ok_bind] at hupdL
          split at hupdL
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupdL
      obtain ⟨R₀, lb, eq⟩ := law depth' hm hg md hmd T R er l T' Y er' run hl runL
      simp only [Lynx.apply_eq, «map_delete_lower_static:ensures/5»]
      simp [run, hl, runL, Erlang.erlang.«element/2», lb, eq, Lynx.Term.true]
      """
    )

    law(map_put_upper_static_key(map, key, value, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_gradual?(value, {depth, node}) and (depth?(depth) and recursive_node?(node)) and
          match?({:ok, _}, Descr.map_put(map, key, value)) and
          match?({:ok, _}, Descr.map_put(Descr.upper_bound(map), key, Descr.upper_bound(value))),
      ensures:
        Descr.equal?(
          Descr.upper_bound(elem(Descr.map_put(map, key, value), 1)),
          elem(Descr.map_put(Descr.upper_bound(map), key, Descr.upper_bound(value)), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_upper_static_key:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: both parts of the map type update the same way at every call depth, so a second deep
      -- invariant covers the updates, where the upper bound of the put holds the dynamic update, the put at the upper
      -- bounds. A gradual value is put through the type holding the map type's upper bound as dynamic part.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨-, hk⟩, -⟩, -⟩, -⟩, -⟩ := checked
      obtain ⟨K, law⟩ := Nest.g_put_upper_static_keyGP canonical_node rn d canonical_map canonical_key canonical_value
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_upper_static_key:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.1.1⟩ hk
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_upper_static_key:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.2⟩
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_upper_static_key:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hput⟩, hputU⟩ := r
      obtain ⟨res, run, rfl | ⟨R, rfl, u, um, uv, r', hu, hum, huv, hr, rfl | ⟨Y, rfl, eq⟩⟩⟩ := law depth' hm
      · rw [run] at hput; simp at hput
      · simp [hum, huv, hr] at hputU
      simp only [Lynx.apply_eq, «map_put_upper_static_key:ensures/5»]
      simp [run, Erlang.erlang.«element/2», hu, hum, huv, hr, eq, Lynx.Term.true]
      """
    )

    law(map_put_lower_static(map, key, value, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and (depth?(depth) and recursive_node?(node)) and
          match?({:ok, _}, Descr.map_put(map, key, value)),
      ensures:
        Descr.equal?(
          Descr.lower_bound(elem(Descr.map_put(map, key, value), 1)),
          got(Descr.map_put(Descr.lower_bound(map), key, value))
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_lower_static:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.2
      -- Any recursive node: both parts of the map type update the same way at every call depth, so a second deep
      -- invariant covers the updates, where the lower bound of the put holds the static update.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨-, hk⟩, hv⟩, -⟩, -⟩ := checked
      obtain ⟨K, law⟩ := Nest.g_put_lower_staticGP canonical_node rn d canonical_map canonical_key canonical_value
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_lower_static:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.1⟩ hk hv
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_lower_static:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨-, hput⟩ := r
      obtain ⟨res, run, rfl | ⟨R, rfl, lo, lm, r', G, rlo, rlm, rr, rG, eq⟩⟩ := law depth' hm
      · rw [run] at hput; simp at hput
      simp only [Lynx.apply_eq, «map_put_lower_static:ensures/5»]
      simp [run, Erlang.erlang.«element/2», rlo, rlm, rr, rG, eq, Lynx.Term.true]
      """
    )

    law(map_update_force(map, key, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_atom(key) and not Descr.empty?(value) and
          match?({:ok, _}, Descr.map_put_key(map, key, value)),
      ensures:
        Descr.equal?(
          elem(Descr.map_update(map, Descr.atom([key]), value, :force, true), 1),
          elem(Descr.map_put_key(map, key, value), 1)
        ) and elem(Descr.map_update(map, Descr.atom([key]), value, :force, true), 2) == [] and
          Descr.equal?(
            elem(Descr.map_update(map, Descr.atom([key]), value, :force, true), 0),
            got(Descr.map_get(map, Descr.atom([key])))
          ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_force:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the forced update and the put run on the group's levels, and give the same maps.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_update_force canonical_node rn d canonical_map canonical_value ht hel a
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_force:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨-, hput⟩ := r
      obtain ⟨resP, runP, rfl | ⟨Y, T, Y', G, T', rfl, runU, eqY, runG, gG, eqT⟩⟩ := law depth' hm
      · rw [runP] at hput; simp at hput
      simp only [Lynx.apply_eq, «map_update_force:ensures/5», runP, Lynx.Except.ok_bind]
      rw [Nest.atom_one a]
      simp [Erlang.erlang.«element/2», Erlang.erlang.«==/2», runU, runG, gG, eqY, eqT, Lynx.Term.true]
      """
    )

    law(map_update_missing(map, key, value, mode, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_atom(key) and mode in [:keep, :reject] and not Descr.empty?(value) and
          match?({:ok, _}, Descr.map_put_key(map, key, value)),
      ensures:
        if Descr.map_fetch_key(map, key) == :badkey do
          Descr.map_update(map, Descr.atom([key]), value, mode, true) == {:error, [badkey: key]}
        else
          Descr.equal?(
            elem(Descr.map_update(map, Descr.atom([key]), value, mode, true), 1),
            elem(Descr.map_put_key(map, key, value), 1)
          ) and elem(Descr.map_update(map, Descr.atom([key]), value, mode, true), 2) == [] and
            Descr.equal?(
              elem(Descr.map_update(map, Descr.atom([key]), value, mode, true), 0),
              got(Descr.map_get(map, Descr.atom([key])))
            )
        end,
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_missing:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the update, the put and the fetch run on the group's levels.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, hmode⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨keep, rfl⟩ : ∃ keep, mode = Nest.modeT keep := by
        by_cases h : mode = .atom "keep"
        · exact ⟨true, by simp [h, Nest.modeT]⟩
        · by_cases h' : mode = .atom "reject"
          · exact ⟨false, by simp [h', Nest.modeT]⟩
          · simp [Lynx.Term.isMember, h, h'] at hmode
      obtain ⟨K, law⟩ := Nest.g_update_missing canonical_node rn d canonical_map canonical_value ht hel a keep
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_missing:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, hput⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨resP, runP, rfl | ⟨Y, resF, rfl, runF, ⟨rfl, runU⟩ | ⟨⟨e, rfl⟩, T, Y', G, T', runU, eqY, runG, gG, eqT⟩⟩⟩ :=
        law depth' hm reb
      · rw [runP] at hput; simp at hput
      · simp only [Lynx.apply_eq, «map_update_missing:ensures/6», runF, Lynx.Except.ok_bind]
        rw [Nest.atom_one a]
        simp [Erlang.erlang.«==/2», runU, Lynx.Term.true]
      · have fetchE : Erlang.erlang.«==/2» (.tuple #[.atom "false", e]) (.atom "badkey") = .ok (.atom "false") := by
          simp [Erlang.erlang.«==/2»]
        simp only [Lynx.apply_eq, «map_update_missing:ensures/6», runF, fetchE, runP, Lynx.Except.ok_bind]
        rw [Nest.atom_one a]
        simp [Erlang.erlang.«element/2», Erlang.erlang.«==/2», runU, runG, gG, eqY, eqT, Lynx.Term.true]
      """
    )

    law(map_update_found(map, key, atoms, value, mode, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and (depth?(depth) and recursive_node?(node)) and mode in [:keep, :reject] and
          unnamed_keys?(key, atoms) and not Descr.empty?(value) and
          Descr.map_update(map, key, value, mode, true) != :badmap,
      ensures:
        match?({:error, _}, Descr.map_update(map, key, value, mode, true)) ==
          Descr.empty?(got(Descr.map_get(map, key))),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_found:requires/7», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the update at the split of the key type over the leveled classes of the node's group
      -- gives an error exactly when `map_get/2` selects no value.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨hmp, hk⟩, hv⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨K, law⟩ := Nest.g_update_foundUG (atoms := atoms) canonical_node rn d canonical_map canonical_key
        canonical_value hmp hk hv
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_found:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨-, hmode⟩, hun⟩, hne⟩, hbad⟩ := r
      obtain ⟨keep, rfl⟩ : ∃ keep : Bool, mode = .atom (if keep then "keep" else "reject") := by
        by_cases h : mode = .atom "keep"
        · exact ⟨Bool.true, h⟩
        by_cases h' : mode = .atom "reject"
        · exact ⟨Bool.false, h'⟩
        simp [Lynx.Term.isMember, h, h'] at hmode
      have hne' : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
          value = .ok (.atom "false") := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            value with
        | error e => rw [h] at hne; simp at hne
        | ok x =>
          rw [h] at hne
          simp only [Lynx.Except.ok_bind] at hne
          by_cases hx : x = .atom "false"
          · rw [hx]
          · by_cases hx' : x = .atom "true"
            · subst hx'; simp [Erlang.erlang.«not/1»] at hne
            · simp [Erlang.erlang.«not/1»] at hne
      cases hr : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
          map key value (.atom (if keep then "keep" else "reject")) (.atom "true") with
      | error e => rw [hr] at hbad; simp at hbad
      | ok r =>
        have nb : r ≠ .atom "badmap" := fun e => by subst e; rw [hr] at hbad; simp [Erlang.erlang.«/=/2»] at hbad
        obtain ⟨G, T', e, runG, gG, eG, hres⟩ := law depth' hm keep hun hne' r hr nb
        simp only [Lynx.apply_eq, «map_update_found:ensures/7»]
        rw [hr]
        rcases hres with ⟨⟨er, rfl⟩, rfl⟩ | ⟨⟨T, Y, er, rfl⟩, rfl⟩
        · simp [runG, gG, eG, Erlang.erlang.«==/2», boolAtom]
        · simp [runG, gG, eG, Erlang.erlang.«==/2», boolAtom]
      """
    )

    law(map_delete_found(map, key, atoms, mode, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:keep, :reject] and unnamed_keys?(key, atoms) and
          Descr.map_update(map, key, :delete, mode, true) != :badmap,
      ensures:
        match?({:error, _}, Descr.map_update(map, key, :delete, mode, true)) ==
          Descr.empty?(got(Descr.map_get(map, key))),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_delete_found:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the deletion finds a key exactly when `map_get/2` finds a value.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨hmp, hk⟩, -⟩, hmode⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨md, rfl, hmd⟩ : ∃ md, mode = .atom md ∧ (md = "keep" ∨ md = "reject") := by
        by_cases h' : mode = .atom "keep"
        · exact ⟨_, h', Or.inl rfl⟩
        by_cases h'' : mode = .atom "reject"
        · exact ⟨_, h'', Or.inr rfl⟩
        simp [Lynx.Term.isMember, h', h''] at hmode
      obtain ⟨K, law⟩ := Nest.g_deleteFoundDG canonical_node rn d canonical_map canonical_key hmp hk md hmd
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_delete_found:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hun⟩, hbad⟩ := r
      cases hr : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
          map key (.atom "delete") (.atom md) (.atom "true") with
      | error e => rw [hr] at hbad; simp at hbad
      | ok r =>
        rw [hr] at hbad
        have nb : r ≠ .atom "badmap" := fun e => by subst e; simp [Erlang.erlang.«/=/2»] at hbad
        obtain ⟨G, T', e, runG, gG, eE, he⟩ := law depth' hm atoms hun r hr nb
        simp only [Lynx.apply_eq, «map_delete_found:ensures/6»]
        rw [hr]
        by_cases hE : ∃ er, r = .tuple #[.atom "error", er]
        · obtain ⟨er, rfl⟩ := hE
          obtain rfl := he.mp ⟨er, rfl⟩
          simp [runG, gG, eE, Erlang.erlang.«==/2», boolAtom, Lynx.Term.true]
        · have e0 : e = Bool.false := by
            cases e
            · rfl
            · exact absurd (he.mpr rfl) hE
          subst e0
          simp only [Lynx.Except.ok_bind, runG, gG, eE]
          split
          · exact absurd ⟨_, rfl⟩ hE
          · simp [Erlang.erlang.«==/2», boolAtom, Lynx.Term.true]
      """
    )

    law(map_update_baddomain(map, key, value, mode, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          arrows_static?(value, {depth, node}) and (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          not Descr.empty?(value) and
          match?({_, _, _}, Descr.map_update(map, key, value, mode, true)),
      ensures:
        baddomains?(
          map,
          key,
          elem(Descr.map_update(map, key, value, mode, true), 2),
          update_kinds()
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_baddomain:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the types of the keys of the kinds are types of the node's group under a deep invariant
      -- covering them, which decides disjointness, `has_baddomain?/2` and `map_get/2` at them.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨hmp, hk⟩, hv⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨K, law⟩ := Nest.g_update_baddomainPB canonical_node rn d canonical_map canonical_key canonical_value
        hmp hk hv
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_baddomain:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨-, hmode⟩, hne⟩, hupd⟩ := r
      obtain ⟨md, rfl, hmd⟩ : ∃ md, mode = .atom md ∧ Nest.Mode md := by
        by_cases h : mode = .atom "force"
        · exact ⟨_, h, Or.inl rfl⟩
        by_cases h' : mode = .atom "keep"
        · exact ⟨_, h', Or.inr (Or.inl rfl)⟩
        by_cases h'' : mode = .atom "reject"
        · exact ⟨_, h'', Or.inr (Or.inr rfl)⟩
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨T, Y, e, run⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key value (.atom md) (.atom "true") =
          .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key value (.atom md) (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      have bd := law depth' hm md hmd reb T Y e run
        ["bitstring_no_binary", "binary", "integer", "float", "pid", "port", "reference", "fun", "tuple", "map",
        "list"] (by simp [Nest.domainKinds])
      simp only [Lynx.apply_eq, «map_update_baddomain:ensures/6»]
      simp [run, Erlang.erlang.«element/2», «update_kinds/0»]
      simpa [Lynx.Term.list] using bd
      """
    )

    law(map_delete_baddomain(map, key, mode, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(key, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          match?({_, _, _}, Descr.map_update(map, key, :delete, mode, true)),
      ensures:
        baddomains?(
          map,
          key,
          elem(Descr.map_update(map, key, :delete, mode, true), 2),
          update_kinds()
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, and the key `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_delete_baddomain:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the types of the keys of the kinds are types of the node's group under a deep invariant
      -- covering them, which decides disjointness, `has_baddomain?/2` and `map_get/2` at them.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨hmp, hk⟩, -⟩, -⟩, -⟩ := checked
      have hmp : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hmp
      obtain ⟨K, law⟩ := Nest.g_delete_baddomainPB canonical_node rn d canonical_map canonical_key hmp hk
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_delete_baddomain:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hmode⟩, hupd⟩ := r
      obtain ⟨md, rfl, hmd⟩ : ∃ md, mode = .atom md ∧ Nest.Mode md := by
        by_cases h : mode = .atom "force"
        · exact ⟨_, h, Or.inl rfl⟩
        by_cases h' : mode = .atom "keep"
        · exact ⟨_, h', Or.inr (Or.inl rfl)⟩
        by_cases h'' : mode = .atom "reject"
        · exact ⟨_, h'', Or.inr (Or.inr rfl)⟩
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨T, Y, e, run⟩ : ∃ T Y e, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key (.atom "delete") (.atom md) (.atom "true") =
          .ok (.tuple #[T, Y, e]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key (.atom "delete") (.atom md) (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      have bd := law depth' hm md hmd T Y e run
        ["bitstring_no_binary", "binary", "integer", "float", "pid", "port", "reference", "fun", "tuple", "map",
        "list"] (by simp [Nest.domainKinds])
      simp only [Lynx.apply_eq, «map_delete_baddomain:ensures/5»]
      simp [run, Erlang.erlang.«element/2», «update_kinds/0»]
      simpa [Lynx.Term.list] using bd
      """
    )

    law(map_put_badmap(map, key, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_atom(key),
      ensures:
        Descr.map_put_key(map, key, value) == :badmap ==
          not (Descr.subtype?(map, Descr.open_map()) and not Descr.empty?(map)),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on.
      simp only [«map_put_badmap:requires/5», Lynx.Term.true] at requires
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at requires; cases requires
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at requires
      simp only [Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨⟨ht, hel⟩, hd⟩, hi⟩ := requires
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec hd
      -- Any recursive node: the put unites the split lines of the map field over the leveled classes of the node's
      -- group, as many levels as the size of the field bounds.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have ht : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨B, law⟩ := Nest.g_put_badmap canonical_node rn d canonical_map canonical_value ht hel a
      refine ⟨B, fun depth deep => ?_⟩
      obtain ⟨res, sT, eE, run, rs, re, h⟩ := law depth deep
      have top : Elixir.Module.Types.Descr.«open_map/0» = .ok Nest.gMapTop := rfl
      simp only [Lynx.apply_eq, «map_put_badmap:ensures/5»]
      rcases h with ⟨rfl, h⟩ | ⟨⟨Y, rfl⟩, rfl, rfl⟩
      · cases sT <;> cases eE <;> simp at h <;>
          simp [run, rs, re, top, Erlang.erlang.«==/2», Erlang.erlang.«not/1», boolAtom, Lynx.Term.true]
      · simp [run, rs, re, top, Erlang.erlang.«==/2», Erlang.erlang.«not/1», boolAtom, Lynx.Term.true]
      """
    )

    law(tuple_insert_fetch(tuple, index, value, depth, node),
      requires:
        arrows_static?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and not Descr.empty?(value) and
          is_map(Descr.tuple_insert_at(tuple, index, value)),
      ensures:
        match?({false, _}, Descr.tuple_fetch(Descr.tuple_insert_at(tuple, index, value), index)) and
          Descr.equal?(
            elem(Descr.tuple_fetch(Descr.tuple_insert_at(tuple, index, value), index), 1),
            value
          ),
      proof: ~LEAN"""
      -- The tuple nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_insert_fetch:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the inserted map is fixed at every call depth, so a second deep invariant covers it, and
      -- its fetch climbs the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» tuple (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_insert_fetch canonical_node rn d canonical_tuple canonical_value ht hel z
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_insert_fetch:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, hmap⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨Y₀, run₀⟩ : ∃ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer z) value = .ok (.map Y) := by
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer z) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨Y, e, run, fetch, eq⟩ := law depth' hm reb ⟨Y₀, run₀⟩
      simp only [Lynx.apply_eq, «tuple_insert_fetch:ensures/5», run, fetch, Lynx.Except.ok_bind]
      simp [Erlang.erlang.«element/2», eq, Lynx.Term.true]
      """
    )

    law(tuple_insert_subtype(left, right, index, small, large, depth, node),
      requires:
        arrows_static?(left, {depth + 1, node}) and arrows_static?(right, {depth + 1, node}) and
          arrows_static?(small, {depth, node}) and arrows_static?(large, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and Descr.subtype?(left, right) and Descr.subtype?(small, large) and
          is_map(Descr.tuple_insert_at(left, index, small)) and
          is_map(Descr.tuple_insert_at(right, index, large)),
      ensures:
        Descr.subtype?(
          Descr.tuple_insert_at(left, index, small),
          Descr.tuple_insert_at(right, index, large)
        ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels and the values `d`, so the proofs run from the bound of level `d + 1` on,
      -- and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_insert_subtype:requires/7», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: the tuples and the values are types with arrows of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hr⟩, hs⟩, hg⟩, -⟩, hi⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hl : «arrows_static?/2» left (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hl
      have hr : «arrows_static?/2» right (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hr
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, run⟩ := Nest.g_tuple_insert_subtype canonical_node rn d canonical_left canonical_right
        canonical_small canonical_large hl hr hs hg z
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_insert_subtype:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨-, hsub⟩, hsubv⟩, hmapL⟩, hmapR⟩ := r
      obtain ⟨YL, runL⟩ : ∃ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') left (.integer z) small = .ok (.map Y) := by
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') left (.integer z) small with
        | error _ => rw [h] at hmapL; cases hmapL
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapL
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapL
          exact ⟨_, rfl⟩
      obtain ⟨YR, runR⟩ : ∃ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') right (.integer z) large = .ok (.map Y) := by
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') right (.integer z) large with
        | error _ => rw [h] at hmapR; cases hmapR
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapR
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapR
          exact ⟨_, rfl⟩
      obtain ⟨YL', YR', rL, rR, sub⟩ := run depth' hm hsub hsubv ⟨YL, runL⟩ ⟨YR, runR⟩
      simp only [Lynx.apply_eq, «tuple_insert_subtype:ensures/7»]
      simp [rL, rR, sub, Lynx.Term.true]
      """
    )

    law(tuple_insert_delete(tuple, index, value, depth, node),
      requires:
        arrows_static?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and not Descr.empty?(value) and
          is_map(Descr.tuple_insert_at(tuple, index, value)),
      ensures:
        Descr.equal?(
          Descr.tuple_delete_at(Descr.tuple_insert_at(tuple, index, value), index),
          tuple
        ),
      proof: ~LEAN"""
      -- The tuple nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_insert_delete:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the inserted map is fixed at every call depth, so a second deep invariant covers it, and
      -- its deletion folds unions over the union levels of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» tuple (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_insert_delete canonical_node rn d canonical_tuple canonical_value ht hel z
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_insert_delete:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, hmap⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨Y, rY⟩ : ∃ Z, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer z) value = .ok (.map Z) := by
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer z) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨Y, Z, run, del, eq⟩ := law depth' hm reb ⟨_, rY⟩
      simp only [Lynx.apply_eq, «tuple_insert_delete:ensures/5», run, del, Lynx.Except.ok_bind]
      simp [eq, Lynx.Term.true]
      """
    )

    law(tuple_insert_other(tuple, index, other, value, depth, node),
      requires:
        arrows_static?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and is_integer(other) and other != index and not Descr.empty?(value) and
          is_map(Descr.tuple_insert_at(tuple, index, value)),
      ensures:
        same_fetch?(
          Descr.tuple_fetch(Descr.tuple_insert_at(tuple, index, value), other),
          Descr.tuple_fetch(tuple, if(other < index, do: other, else: other - 1))
        ),
      proof: ~LEAN"""
      -- The tuple nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_insert_other:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: the inserted map is fixed at every call depth, so a second deep invariant covers it, and
      -- both fetches climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, ho⟩, hoi⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» tuple (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨q, rfl⟩ : ∃ q : Int, other = .integer q := by
        cases other <;> simp [Erlang.erlang.«is_integer/1»] at ho
        exact ⟨_, rfl⟩
      have qz : q ≠ z := by
        intro e; subst e; simp [Erlang.erlang.«/=/2»] at hoi
      -- The insert into the tuples gives a map, at every call depth from the bound on.
      have hmapAt : ∀ depth', bound ≤ depth' → ∃ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer z) value = .ok (.map Y) := by
        intro depth' hb
        have r := requires depth' hb
        simp only [Lynx.apply_eq, «tuple_insert_other:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        obtain ⟨-, hmap⟩ := r
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer z) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      have zpos : 0 ≤ z := by
        obtain ⟨Y, h⟩ := hmapAt bound (Nat.le_refl _)
        exact Nest.g_insert_nonneg canonical_node rn (d + 1) canonical_tuple ht h
      by_cases qneg : q < 0
      · refine ⟨bound, fun depth' deep => ?_⟩
        obtain ⟨Y, run⟩ := hmapAt depth' deep
        have lt : q < z := by omega
        simp only [Lynx.apply_eq, «tuple_insert_other:ensures/6», run, Lynx.Except.ok_bind]
        simp [Nest.fetch_neg _ _ qneg, Erlang.erlang.«</2», Int.compare_eq_lt, lt, pure, Except.pure,
          «same_fetch?/2», Erlang.erlang.«==/2», Lynx.Term.true]
      obtain ⟨o, rfl⟩ : ∃ o : Nat, q = o := ⟨q.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_insert_other canonical_node rn d canonical_tuple canonical_value ht hel z o qz
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_insert_other:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, -⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨Y, a, b, run, ra, rb, same⟩ := law depth' hm reb (hmapAt depth' hb)
      simp only [Lynx.apply_eq, «tuple_insert_other:ensures/6», run, ra, Lynx.Except.ok_bind]
      by_cases hlt : (o : Int) < z
      · simp only [hlt, ite_true] at rb
        simp [rb, Erlang.erlang.«</2», Int.compare_eq_lt, hlt, pure, Except.pure, same]
      · simp only [hlt, ite_false] at rb
        simp [rb, Erlang.erlang.«</2», Int.compare_eq_lt, hlt, Erlang.erlang.«-/2_integers», same]
      """
    )

    law(tuple_replace_fetch(tuple, index, value, depth, node),
      requires:
        arrows_static?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and not Descr.empty?(value) and
          is_map(Descr.tuple_replace_at(tuple, index, value)),
      ensures:
        match?({false, _}, Descr.tuple_fetch(Descr.tuple_replace_at(tuple, index, value), index)) and
          Descr.equal?(
            elem(Descr.tuple_fetch(Descr.tuple_replace_at(tuple, index, value), index), 1),
            value
          ),
      proof: ~LEAN"""
      -- The tuple nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_replace_fetch:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the replaced map is fixed at every call depth, so a second deep invariant covers it, where
      -- the operations on it climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, hmap₀⟩ := checked
      have ht : «arrows_static?/2» tuple (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · rw [Nest.replace_neg _ _ _ neg] at hmap₀; simp [Erlang.erlang.«is_map/1»] at hmap₀
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_replace_fetch canonical_node rn d canonical_tuple canonical_value ht hel i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_replace_fetch:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, hmap⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨Y₀, run₀⟩ : ∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map Y) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨Y, e, run, fetch, eq⟩ := law depth' hm reb ⟨Y₀, run₀⟩
      simp only [Lynx.apply_eq, «tuple_replace_fetch:ensures/5», run, fetch, Lynx.Except.ok_bind]
      simp [Erlang.erlang.«element/2», eq, Lynx.Term.true]
      """
    )

    law(tuple_replace_other(tuple, index, other, value, depth, node),
      requires:
        arrows_static?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and is_integer(other) and other != index and not Descr.empty?(value) and
          is_map(Descr.tuple_replace_at(tuple, index, value)),
      ensures:
        same_fetch?(
          Descr.tuple_fetch(Descr.tuple_replace_at(tuple, index, value), other),
          Descr.tuple_fetch(tuple, other)
        ),
      proof: ~LEAN"""
      -- The tuple nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_replace_other:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: the replaced map is fixed at every call depth, so a second deep invariant covers it, where
      -- the operations on it climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, ho⟩, hoi⟩, -⟩, hmap₀⟩ := checked
      obtain ⟨q, rfl⟩ : ∃ q : Int, other = .integer q := by
        cases other <;> simp [Erlang.erlang.«is_integer/1»] at ho
        exact ⟨_, rfl⟩
      have ht : «arrows_static?/2» tuple (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · rw [Nest.replace_neg _ _ _ neg] at hmap₀; simp [Erlang.erlang.«is_map/1»] at hmap₀
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      have qi : q ≠ (i : Int) := by
        intro e; subst e; simp [Erlang.erlang.«/=/2»] at hoi
      by_cases qneg : q < 0
      · refine ⟨bound, fun depth' deep => ?_⟩
        have r := requires depth' deep
        simp only [Lynx.apply_eq, «tuple_replace_other:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        have hmap := r.2
        obtain ⟨Y₀, run₀⟩ : ∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map Y) := by
          cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
              (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
          | error _ => rw [h] at hmap; cases hmap
          | ok r =>
            rw [h, Lynx.Except.ok_bind] at hmap
            cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
            exact ⟨_, rfl⟩
        simp only [Lynx.apply_eq, «tuple_replace_other:ensures/6», run₀, Lynx.Except.ok_bind]
        simp [Nest.fetch_neg _ _ qneg, «same_fetch?/2», Erlang.erlang.«==/2», Lynx.Term.true]
      obtain ⟨o, rfl⟩ : ∃ o : Nat, q = o := ⟨q.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_replace_other canonical_node rn d canonical_tuple canonical_value ht hel i o
        (by intro e; apply qi; rw [e])
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_replace_other:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, hmap⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨Y₀, run₀⟩ : ∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map Y) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨Y, a, b, run, ra, rb, same⟩ := law depth' hm reb ⟨Y₀, run₀⟩
      simp only [Lynx.apply_eq, «tuple_replace_other:ensures/6», run, Lynx.Except.ok_bind]
      simp [ra, rb, same, Lynx.Term.true]
      """
    )

    law(tuple_replace_subtype(left, right, index, small, large, depth, node),
      requires:
        arrows_static?(left, {depth + 1, node}) and arrows_static?(right, {depth + 1, node}) and
          arrows_static?(small, {depth, node}) and arrows_static?(large, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and Descr.subtype?(left, right) and Descr.subtype?(small, large) and
          is_map(Descr.tuple_replace_at(left, index, small)) and
          is_map(Descr.tuple_replace_at(right, index, large)),
      ensures:
        Descr.subtype?(
          Descr.tuple_replace_at(left, index, small),
          Descr.tuple_replace_at(right, index, large)
        ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels and the values `d`, so the proofs run from the bound of level `d + 1` on,
      -- and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_replace_subtype:requires/7», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: the deletions run over the union levels of the node's group, and the insertions over the
      -- top level.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hr⟩, hs⟩, hg⟩, -⟩, hi⟩, -⟩, -⟩, -⟩, -⟩ := checked
      have hl : «arrows_static?/2» left (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hl
      have hr : «arrows_static?/2» right (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hr
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · refine ⟨bound, fun depth' deep => ?_⟩
        have hf := requires depth' deep
        simp only [Lynx.apply_eq, «tuple_replace_subtype:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at hf
        have hmap := hf.1.2
        rw [Nest.replace_neg _ _ _ neg] at hmap; simp [Erlang.erlang.«is_map/1»] at hmap
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_replace_subtype canonical_node rn d canonical_left canonical_right canonical_small
        canonical_large hl hr hs hg i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_replace_subtype:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨-, hsub⟩, hsubv⟩, hmapL⟩, hmapR⟩ := r
      obtain ⟨YL, rYL⟩ : ∃ Z, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') left (.integer i) small = .ok (.map Z) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') left (.integer i) small with
        | error _ => rw [h] at hmapL; cases hmapL
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapL
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapL
          exact ⟨_, rfl⟩
      obtain ⟨YR, rYR⟩ : ∃ Z, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') right (.integer i) large = .ok (.map Z) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') right (.integer i) large with
        | error _ => rw [h] at hmapR; cases hmapR
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapR
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapR
          exact ⟨_, rfl⟩
      obtain ⟨YL, YR, runL, runR, sub⟩ := law depth' hm hsub hsubv ⟨_, rYL⟩ ⟨_, rYR⟩
      simp only [Lynx.apply_eq, «tuple_replace_subtype:ensures/7»]
      simp [runL, runR, sub, Lynx.Term.true]
      """
    )

    law(tuple_replace_badindex(tuple, index, value, depth, node),
      requires:
        arrows_static?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and index >= 0 and Descr.subtype?(tuple, Descr.tuple()) and
          not Descr.empty?(tuple),
      ensures:
        case Descr.tuple_replace_at(tuple, index, value) do
          :badindex ->
            not Descr.subtype?(tuple, Descr.open_tuple(:lists.duplicate(index + 1, Descr.term())))

          result when is_map(result) ->
            Descr.subtype?(tuple, Descr.open_tuple(:lists.duplicate(index + 1, Descr.term())))

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- The tuple nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_replace_badindex:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the deletion runs over the union levels of the node's group, and the insertion over the
      -- top level.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨⟨hs, hel⟩, -⟩, hi⟩, hnn⟩, -⟩, -⟩ := checked
      have hs : «arrows_static?/2» tuple (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hs
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := by
        refine ⟨z.toNat, ?_⟩
        by_cases neg : z < 0
        · simp [Erlang.erlang.«>=/2», Int.isGE_compare, neg] at hnn
        · omega
      obtain ⟨K, law⟩ := Nest.g_replace_badindex canonical_node rn d canonical_tuple canonical_value hs hel i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_replace_badindex:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, htup⟩, hne⟩ := r
      rw [show Elixir.Module.Types.Descr.«tuple/0» = .ok Nest.tupTop from rfl, Lynx.Except.ok_bind] at htup
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      have dup' : Erlang.lists.«duplicate/2» (.integer ((i : Int) + 1)) (.atom "term") =
          .ok (Lynx.Term.list (List.replicate (i + 1) (.atom "term"))) := by simpa using dup_nat (.atom "term") (i + 1)
      obtain ⟨res, O, s, run, rot, sub, ⟨rfl, rfl⟩ | ⟨rfl, Z, rfl⟩⟩ := law depth' hm htup reb
      · simp only [Lynx.apply_eq, «tuple_replace_badindex:ensures/5»]
        simp [run, Elixir.Module.Types.Descr.«term/0», dup', rot, sub,
          Erlang.erlang.«not/1», Lynx.Term.true, boolAtom]
      · simp only [Lynx.apply_eq, «tuple_replace_badindex:ensures/5»]
        simp [run, Elixir.Module.Types.Descr.«term/0», dup', rot, sub, Erlang.erlang.«is_map/1»,
          Erlang.erlang.«not/1», Lynx.Term.true, boolAtom]
      """
    )

    law(tuple_replace_idempotent(tuple, index, value, depth, node),
      requires:
        arrows_static?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and not Descr.empty?(value) and
          is_map(Descr.tuple_replace_at(tuple, index, value)),
      ensures:
        Descr.equal?(
          Descr.tuple_replace_at(Descr.tuple_replace_at(tuple, index, value), index, value),
          Descr.tuple_replace_at(tuple, index, value)
        ),
      proof: ~LEAN"""
      -- The tuple nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_replace_idempotent:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the replaced map is fixed at every call depth, so a second deep invariant covers it, where
      -- the operations on it climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩, hmap₀⟩ := checked
      have ht : «arrows_static?/2» tuple (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · rw [Nest.replace_neg _ _ _ neg] at hmap₀; simp [Erlang.erlang.«is_map/1»] at hmap₀
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_replace_idempotent canonical_node rn d canonical_tuple canonical_value ht hel i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_replace_idempotent:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hne⟩, hmap⟩ := r
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨Y₀, run₀⟩ : ∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map Y) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨Y, Y₂, run, run₂, eq⟩ := law depth' hm reb ⟨Y₀, run₀⟩
      simp only [Lynx.apply_eq, «tuple_replace_idempotent:ensures/5», run, run₂, Lynx.Except.ok_bind]
      rw [eq]
      rfl
      """
    )

    law(tuple_replace_hold(tuple, index, value, depth, node),
      requires:
        arrows_static?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and is_map(Descr.tuple_replace_at(tuple, index, value)),
      ensures:
        Descr.subtype?(
          Descr.opt_intersection(
            tuple,
            Descr.open_tuple(:lists.duplicate(index, Descr.term()) ++ [value])
          ),
          Descr.tuple_replace_at(tuple, index, value)
        ),
      proof: ~LEAN"""
      -- The tuple nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_replace_hold:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the deletion runs over the union levels of the node's group, and the insertion over the
      -- top level.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨ht, hel⟩, -⟩, hi⟩, -⟩ := checked
      have ht : «arrows_static?/2» tuple (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · refine ⟨bound, fun depth' deep => ?_⟩
        have hf := requires depth' deep
        simp only [Lynx.apply_eq, «tuple_replace_hold:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at hf
        have hmap := hf.2
        rw [Nest.replace_neg _ _ _ neg] at hmap; simp [Erlang.erlang.«is_map/1»] at hmap
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_replace_hold canonical_node rn d canonical_tuple canonical_value ht hel i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_replace_hold:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      have hmap := r.2
      obtain ⟨Y, rY⟩ : ∃ Z, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map Z) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨Y, O, I, run, rot, ri, sub⟩ := law depth' hm ⟨_, rY⟩
      simp only [Lynx.apply_eq, «tuple_replace_hold:ensures/5»]
      simp only [Elixir.Module.Types.Descr.«term/0», dup_nat, Lynx.Except.ok_bind]
      simp [Erlang.erlang.«element/2»]
      rw [append_list, Lynx.Except.ok_bind, rot, Lynx.Except.ok_bind, ri, Lynx.Except.ok_bind, run, Lynx.Except.ok_bind,
        sub]
      """
    )

    law(tuple_delete_subtype(left, right, index, depth, node),
      requires:
        arrows_static?(left, {depth, node}) and arrows_static?(right, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and Descr.subtype?(left, right) and
          is_map(Descr.tuple_delete_at(left, index)) and
          is_map(Descr.tuple_delete_at(right, index)),
      ensures:
        Descr.subtype?(Descr.tuple_delete_at(left, index), Descr.tuple_delete_at(right, index)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the precondition from its
      -- own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_delete_subtype:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the deletions fold unions over the union levels of the node's group, and their results
      -- are maps over the top level.
      obtain ⟨⟨⟨⟨⟨⟨hl, hr⟩, -⟩, hi⟩, -⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · refine ⟨bound, fun depth' deep => ?_⟩
        have hf := requires depth' deep
        simp only [Lynx.apply_eq, «tuple_delete_subtype:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at hf
        have hmapL := hf.1.2
        exfalso
        refine Nest.g_delete_neg canonical_node rn d canonical_left (by simpa using hl) neg
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') ?_
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') left (.integer z) with
        | error _ => rw [h] at hmapL; cases hmapL
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapL
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapL
          exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_delete_subtype canonical_node rn d canonical_left canonical_right
        (by simpa using hl) (by simpa using hr) i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_delete_subtype:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at r
      obtain ⟨⟨⟨-, hsub⟩, hmapL⟩, hmapR⟩ := r
      obtain ⟨ZL, rZL⟩ : ∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') left (.integer i) = .ok (.map Z) := by
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') left (.integer i) with
        | error _ => rw [h] at hmapL; cases hmapL
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapL
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapL
          exact ⟨_, rfl⟩
      obtain ⟨ZR, rZR⟩ : ∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') right (.integer i) = .ok (.map Z) := by
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') right (.integer i) with
        | error _ => rw [h] at hmapR; cases hmapR
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapR
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapR
          exact ⟨_, rfl⟩
      obtain ⟨ZL, ZR, runL, runR, sub⟩ := law depth' hm hsub ⟨_, rZL⟩ ⟨_, rZR⟩
      simp only [Lynx.apply_eq, «tuple_delete_subtype:ensures/5»]
      simp [runL, runR, sub, Lynx.Term.true]
      """
    )

    law(tuple_delete_fetch(tuple, index, other, depth, node),
      requires:
        arrows_static?(tuple, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          is_integer(other) and
          is_map(Descr.tuple_delete_at(tuple, index)),
      ensures:
        same_fetch?(
          Descr.tuple_fetch(Descr.tuple_delete_at(tuple, index), other),
          Descr.tuple_fetch(tuple, if(other < index, do: other, else: other + 1))
        ),
      proof: ~LEAN"""
      -- The type nests at most `d` levels, so the proofs run from the bound of level `d` on, and the precondition from its
      -- own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_delete_fetch:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the deletion is fixed at every call depth, so a second deep invariant covers it, and both
      -- fetches climb the leveled classes of the node's group.
      obtain ⟨⟨⟨⟨hs, -⟩, hi⟩, ho⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨q, rfl⟩ : ∃ q : Int, other = .integer q := by
        cases other <;> simp [Erlang.erlang.«is_integer/1»] at ho
        exact ⟨_, rfl⟩
      -- The deletion gives a map, at every call depth from the bound on.
      have hmapAt : ∀ depth', bound ≤ depth' → ∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer z) = .ok (.map Z) := by
        intro depth' hb
        have r := requires depth' hb
        simp only [Lynx.apply_eq, «tuple_delete_fetch:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at r
        have hmap := r.2
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer z) with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · exfalso
        exact Nest.g_delete_neg canonical_node rn d canonical_tuple (by simpa using hs) neg
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table bound) (hmapAt bound (Nat.le_refl _))
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      by_cases qneg : q < 0
      · refine ⟨bound, fun depth' deep => ?_⟩
        obtain ⟨Z, run⟩ := hmapAt depth' deep
        have lt : q < (i : Int) := by omega
        simp only [Lynx.apply_eq, «tuple_delete_fetch:ensures/5», run, Lynx.Except.ok_bind]
        simp [Nest.fetch_neg _ _ qneg, Erlang.erlang.«</2», Int.compare_eq_lt, lt, pure, Except.pure,
          «same_fetch?/2», Erlang.erlang.«==/2», Lynx.Term.true]
      obtain ⟨o, rfl⟩ : ∃ o : Nat, q = o := ⟨q.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_delete_fetch canonical_node rn d canonical_tuple (by simpa using hs) i o
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      obtain ⟨Z, a, b, run, ra, rb, same⟩ := law depth' hm (hmapAt depth' hb)
      simp only [Lynx.apply_eq, «tuple_delete_fetch:ensures/5», run, Lynx.Except.ok_bind]
      by_cases hoi : o < i
      · have lt : (o : Int) < (i : Int) := by omega
        simp only [hoi, ite_true] at rb
        simp [ra, rb, Erlang.erlang.«</2», Int.compare_eq_lt, lt, pure, Except.pure, same, Lynx.Term.true]
      · have nlt : ¬(o : Int) < (i : Int) := by omega
        simp only [hoi, ite_false] at rb
        have rb' : Elixir.Module.Types.Descr.«tuple_fetch/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            tuple (.integer ((o : Int) + 1)) = .ok b := by simpa using rb
        simp [ra, rb', Erlang.erlang.«</2», Int.compare_eq_lt, nlt, Erlang.erlang.«+/2_integers», same,
          Lynx.Term.true]
      """
    )

    law(tuple_delete_sound(tuple, index, depth, node),
      requires:
        arrows_static?(tuple, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          is_map(Descr.tuple_delete_at(tuple, index)),
      ensures:
        Descr.subtype?(
          Descr.opt_intersection(
            tuple,
            Descr.open_tuple(:lists.duplicate(index + 1, Descr.term()))
          ),
          Descr.tuple_insert_at(Descr.tuple_delete_at(tuple, index), index, Descr.term())
        ),
      proof: ~LEAN"""
      -- The type nests at most `d` levels, so the proofs run from the bound of level `d` on, and the precondition from its
      -- own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_delete_sound:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the deletion folds unions over the union levels of the node's group, and the inserted
      -- maps are maps over the top level.
      obtain ⟨⟨⟨hs, -⟩, hi⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · refine ⟨bound, fun depth' deep => ?_⟩
        have hf := requires depth' deep
        simp only [Lynx.apply_eq, «tuple_delete_sound:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at hf
        have hmap := hf.2
        exfalso
        refine Nest.g_delete_neg canonical_node rn d canonical_tuple (by simpa using hs) neg
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') ?_
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer z) with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_delete_sound canonical_node rn d canonical_tuple (by simpa using hs) i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have hf := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_delete_sound:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at hf
      have hmap := hf.2
      obtain ⟨Z, rZ⟩ : ∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) = .ok (.map Z) := by
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨Z, O, I, Y, run, rot, ri, ry, sub⟩ := law depth' hm ⟨_, rZ⟩
      have dup₁ : Erlang.lists.«duplicate/2» (.integer ((i : Int) + 1)) (.atom "term") =
          .ok (Lynx.Term.list (List.replicate (i + 1) (.atom "term"))) := by simpa using dup_nat (.atom "term") (i + 1)
      simp only [Lynx.apply_eq, «tuple_delete_sound:ensures/4»]
      simp only [Elixir.Module.Types.Descr.«term/0», pure, Except.pure, Lynx.Except.ok_bind, Erlang.erlang.«+/2_integers»,
        dup₁, rot, ri, run, ry]
      simp [sub, Lynx.Term.true]
      """
    )

    law(tuple_delete_least(tuple, index, other, depth, node),
      requires:
        arrows_static?(tuple, {depth, node}) and arrows_static?(other, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and is_map(Descr.tuple_delete_at(tuple, index)) and
          is_map(Descr.tuple_insert_at(other, index, Descr.term())) and
          Descr.subtype?(tuple, Descr.tuple_insert_at(other, index, Descr.term())),
      ensures: Descr.subtype?(Descr.tuple_delete_at(tuple, index), other),
      proof: ~LEAN"""
      -- The type nests at most `d` levels, so the proofs run from the bound of level `d` on, and the precondition from its
      -- own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_delete_least:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the inserted map is fixed at every call depth, so a second deep invariant covers it, and
      -- the deletion folds unions over the union levels of the node's group.
      obtain ⟨⟨⟨⟨⟨⟨hs, ho⟩, -⟩, hi⟩, -⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      by_cases neg : z < 0
      · refine ⟨bound, fun depth' deep => ?_⟩
        have hf := requires depth' deep
        simp only [Lynx.apply_eq, «tuple_delete_least:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at hf
        have hmap := hf.1.1.2
        exfalso
        refine Nest.g_delete_neg canonical_node rn d canonical_tuple (by simpa using hs) neg
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') ?_
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer z) with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
      obtain ⟨K, law⟩ := Nest.g_delete_least canonical_node rn d canonical_tuple canonical_other
        (by simpa using hs) (by simpa using ho) i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_delete_least:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at r
      obtain ⟨⟨⟨-, hmap⟩, hins⟩, hsub⟩ := r
      simp only [Elixir.Module.Types.Descr.«term/0», pure, Except.pure, Lynx.Except.ok_bind] at hins hsub
      obtain ⟨Z, rZ⟩ : ∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) = .ok (.map Z) := by
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨Y, rY⟩ : ∃ Z, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') other (.integer i) (.atom "term") = .ok (.map Z) := by
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') other (.integer i) (.atom "term") with
        | error _ => rw [h] at hins; cases hins
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hins
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hins
          exact ⟨_, rfl⟩
      rw [rY, Lynx.Except.ok_bind] at hsub
      obtain ⟨Z, run, sub⟩ := law depth' hm ⟨_, rZ⟩ ⟨_, rY, hsub⟩
      simp only [Lynx.apply_eq, «tuple_delete_least:ensures/5»]
      simp [run, sub, Lynx.Term.true]
      """
    )

    law(tuple_delete_badindex(tuple, index, depth, node),
      requires:
        arrows_static?(tuple, {depth, node}) and (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and
          Descr.subtype?(tuple, Descr.tuple()) and not Descr.empty?(tuple),
      ensures:
        case Descr.tuple_delete_at(tuple, index) do
          :badindex ->
            not Descr.subtype?(tuple, Descr.open_tuple(:lists.duplicate(index + 1, Descr.term())))

          result when is_map(result) ->
            Descr.subtype?(tuple, Descr.open_tuple(:lists.duplicate(index + 1, Descr.term())))

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the
      -- precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_delete_badindex:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the deletion runs over the union levels of the node's group.
      obtain ⟨⟨⟨⟨⟨hs, -⟩, hi⟩, hnn⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := by
        refine ⟨z.toNat, ?_⟩
        by_cases neg : z < 0
        · simp [Erlang.erlang.«>=/2», Int.isGE_compare, neg] at hnn
        · omega
      obtain ⟨K, law⟩ := Nest.g_delete_badindex canonical_node rn d canonical_tuple (by simpa using hs) i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_delete_badindex:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, htup⟩, hne⟩ := r
      rw [show Elixir.Module.Types.Descr.«tuple/0» = .ok Nest.tupTop from rfl, Lynx.Except.ok_bind] at htup
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      have dup' : Erlang.lists.«duplicate/2» (.integer ((i : Int) + 1)) (.atom "term") =
          .ok (Lynx.Term.list (List.replicate (i + 1) (.atom "term"))) := by simpa using dup_nat (.atom "term") (i + 1)
      obtain ⟨res, O, s, run, rot, sub, ⟨rfl, rfl⟩ | ⟨rfl, Z, rfl⟩⟩ := law depth' hm htup reb
      · simp only [Lynx.apply_eq, «tuple_delete_badindex:ensures/4»]
        simp [run, Elixir.Module.Types.Descr.«term/0», dup', rot, sub,
          Erlang.erlang.«not/1», Lynx.Term.true, boolAtom]
      · simp only [Lynx.apply_eq, «tuple_delete_badindex:ensures/4»]
        simp [run, Elixir.Module.Types.Descr.«term/0», dup', rot, sub, Erlang.erlang.«is_map/1»,
          Erlang.erlang.«not/1», Lynx.Term.true, boolAtom]
      """
    )

    law(tuple_values_sound(tuple, index, depth, node),
      requires:
        arrows_static?(tuple, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and
          Descr.tuple_values(tuple) != :badtuple,
      ensures:
        Descr.subtype?(
          Descr.opt_intersection(
            tuple,
            Descr.open_tuple(:lists.duplicate(index + 1, Descr.term()))
          ),
          Descr.open_tuple(:lists.duplicate(index, Descr.term()) ++ [Descr.tuple_values(tuple)])
        ),
      proof: ~LEAN"""
      -- The type nests at most `d` levels, so the proofs run from the bound of level `d` on, and the precondition from its
      -- own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_values_sound:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the fold of the values climbs the leveled classes of the node's group, as many levels as
      -- the literals of the tuple field, one more for the intersection, and the open tuple is a map over them.
      obtain ⟨⟨⟨⟨hs, -⟩, hi⟩, hnn⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := by
        refine ⟨z.toNat, ?_⟩
        by_cases neg : z < 0
        · simp [Erlang.erlang.«>=/2», Int.isGE_compare, neg] at hnn
        · omega
      obtain ⟨K, law⟩ := Nest.g_values_sound canonical_node rn d canonical_tuple (by simpa using hs) i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_values_sound:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at r
      obtain ⟨-, hnb⟩ := r
      obtain ⟨r₀, run₀⟩ : ∃ r, Elixir.Module.Types.Descr.«tuple_values/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok r := by
        cases h : Elixir.Module.Types.Descr.«tuple_values/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hnb; cases hnb
        | ok r => exact ⟨r, rfl⟩
      have nb : r₀ ≠ .atom "badtuple" := by
        intro e; subst e; simp [run₀, Erlang.erlang.«/=/2»] at hnb
      obtain ⟨res, O₁, c, O₂, run, rot₁, rc, rot₂, sub⟩ := law depth' hm ⟨r₀, run₀, nb⟩
      have dup₁ : Erlang.lists.«duplicate/2» (.integer ((i : Int) + 1)) (.atom "term") =
          .ok (Lynx.Term.list (List.replicate (i + 1) (.atom "term"))) := by simpa using dup_nat (.atom "term") (i + 1)
      simp only [Lynx.apply_eq, «tuple_values_sound:ensures/4»]
      simp only [Elixir.Module.Types.Descr.«term/0», pure, Except.pure, Lynx.Except.ok_bind,
        Erlang.erlang.«+/2_integers», dup₁, rot₁, rc, dup_nat, run]
      rw [append_list, Lynx.Except.ok_bind, rot₂, Lynx.Except.ok_bind]
      simp [sub, Lynx.Term.true]
      """
    )

    law(tuple_values_least(tuple, sizes, value, depth, node),
      requires:
        arrows_static?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          sizes?(sizes) and Descr.tuple_values(tuple) != :badtuple and
          Descr.subtype?(tuple, closed_tuples(sizes, value)),
      ensures: Descr.subtype?(Descr.tuple_values(tuple), value),
      proof: ~LEAN"""
      -- The tuple nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_values_least:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the fold of the values climbs the leveled classes of the node's group, as many levels as
      -- the literals of the tuple field, and the closed tuples are maps over those classes.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hs⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» tuple (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨ns, rfl⟩ := Nest.sizes_nat hs
      obtain ⟨K, law⟩ := Nest.g_values_least canonical_node rn d canonical_tuple canonical_value ht hel ns
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_values_least:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hnb⟩, hsub⟩ := r
      obtain ⟨r₀, run₀⟩ : ∃ r, Elixir.Module.Types.Descr.«tuple_values/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok r := by
        cases h : Elixir.Module.Types.Descr.«tuple_values/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hnb; cases hnb
        | ok r => exact ⟨r, rfl⟩
      have nb : r₀ ≠ .atom "badtuple" := by
        intro e; subst e; simp [run₀, Erlang.erlang.«/=/2»] at hnb
      obtain ⟨C, rC⟩ : ∃ C, «closed_tuples/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
          (Lynx.Term.list (ns.map fun k : Nat => Lynx.Term.integer (k : Int))) value = .ok C := by
        cases h : «closed_tuples/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            (Lynx.Term.list (ns.map fun k : Nat => Lynx.Term.integer (k : Int))) value with
        | error _ => rw [h] at hsub; cases hsub
        | ok C => exact ⟨C, rfl⟩
      rw [rC, Lynx.Except.ok_bind] at hsub
      obtain ⟨res, run, sub⟩ := law depth' hm ⟨r₀, run₀, nb⟩ ⟨C, rC, hsub⟩
      simp only [Lynx.apply_eq, «tuple_values_least:ensures/5», run, Lynx.Except.ok_bind, sub]
      rfl
      """
    )

    law(tuple_values_badtuple(tuple, depth, node),
      requires:
        arrows_static?(tuple, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.tuple_values(tuple) == :badtuple ==
          (Descr.empty?(tuple) or not Descr.subtype?(tuple, Descr.tuple())),
      proof: ~LEAN"""
      -- The type nests at most `d` levels, so the proofs run from the bound of level `d` on.
      simp only [«tuple_values_badtuple:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨hs, hdep⟩ := requires
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec hdep
      -- Any recursive node: the fold of the values climbs the leveled classes of the node's group, as many levels as
      -- the literals of the tuple field.
      obtain ⟨B, law⟩ := Nest.g_values_badtuple canonical_node rn d canonical_tuple (by simpa using hs)
      refine ⟨B, fun depth deep => ?_⟩
      obtain ⟨res, e, s, run, re, rs, h⟩ := law depth deep
      have tup : Elixir.Module.Types.Descr.«tuple/0» = .ok Nest.tupTop := rfl
      simp only [Lynx.apply_eq, «tuple_values_badtuple:ensures/3»]
      rcases h with ⟨rfl, rfl | rfl⟩ | ⟨st, rfl, rfl⟩
      · cases s <;> simp [run, re, rs, tup, Erlang.erlang.«==/2», Erlang.erlang.«not/1», Lynx.Except.orElse,
          boolAtom, Lynx.Term.true]
      · cases e <;> simp [run, re, rs, tup, Erlang.erlang.«==/2», Erlang.erlang.«not/1», Lynx.Except.orElse,
          boolAtom, Lynx.Term.true]
      · rcases st with rfl | ⟨Y, rfl, -⟩ | ⟨k, x, S, rfl⟩ <;>
          simp [run, re, rs, tup, Erlang.erlang.«==/2», Erlang.erlang.«not/1», Lynx.Except.orElse,
            boolAtom, Lynx.Term.true]
      """
    )

    law(tuple_insert_upper(tuple, index, value, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and arrows_gradual?(value, {depth, node}) and
          not Descr.empty?(value) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and is_map(Descr.tuple_insert_at(tuple, index, value)) and
          is_map(Descr.tuple_insert_at(Descr.upper_bound(tuple), index, Descr.upper_bound(value))),
      ensures:
        Descr.equal?(
          Descr.upper_bound(Descr.tuple_insert_at(tuple, index, value)),
          Descr.tuple_insert_at(Descr.upper_bound(tuple), index, Descr.upper_bound(value))
        ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels and the value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_insert_upper:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: a deep invariant covers the intersections with the long enough tuples and the
      -- insertions of both parts of the value, named before it is chosen; the insertions are united at one fold.
      obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hi⟩, hi0⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_insert_upper canonical_node rn d canonical_tuple canonical_value i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_insert_upper:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨hg, hgv⟩, -⟩, -⟩, -⟩, -⟩, hmap⟩, hmapB⟩ := r
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map R) := by
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨u, ru⟩ : ∃ u, Elixir.Module.Types.Descr.«upper_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok u := by
        cases h : Elixir.Module.Types.Descr.«upper_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok u => exact ⟨u, rfl⟩
      rw [ru, Lynx.Except.ok_bind] at hmapB
      obtain ⟨uv, ruv⟩ : ∃ uv, Elixir.Module.Types.Descr.«upper_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok uv := by
        cases h : Elixir.Module.Types.Descr.«upper_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok u => exact ⟨u, rfl⟩
      rw [ruv, Lynx.Except.ok_bind] at hmapB
      obtain ⟨R₂, run₂⟩ : ∃ R₂, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) uv = .ok (.map R₂) := by
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) uv with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapB
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapB
          exact ⟨_, rfl⟩
      obtain ⟨b, rb, eq⟩ := law depth' hK (by simpa using hg) (by simpa using hgv) R run u uv R₂ ru ruv run₂
      simp only [Lynx.apply_eq, «tuple_insert_upper:ensures/5»]
      simp [run, ru, ruv, run₂, rb, eq, Lynx.Term.true]
      """
    )

    law(tuple_insert_lower(tuple, index, value, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          not Descr.empty?(value) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and is_map(Descr.tuple_insert_at(tuple, index, value)) and
          is_map(Descr.tuple_insert_at(Descr.lower_bound(tuple), index, value)),
      ensures:
        Descr.equal?(
          Descr.lower_bound(Descr.tuple_insert_at(tuple, index, value)),
          Descr.tuple_insert_at(Descr.lower_bound(tuple), index, value)
        ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels and the value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_insert_lower:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: a deep invariant covers the intersection of the dynamic part with the long enough
      -- tuples and the insertions, named before it is chosen; the lower bound is the insertion into the static part.
      obtain ⟨⟨⟨⟨⟨⟨⟨-, hgv⟩, -⟩, -⟩, hi⟩, hi0⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_insert_lower canonical_node rn d canonical_tuple canonical_value
        (by simpa using hgv) i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_insert_lower:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, -⟩, -⟩, hmap⟩, hmapB⟩ := r
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map R) := by
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨u, ru⟩ : ∃ u, Elixir.Module.Types.Descr.«lower_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok u := by
        cases h : Elixir.Module.Types.Descr.«lower_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok u => exact ⟨u, rfl⟩
      rw [ru, Lynx.Except.ok_bind] at hmapB
      obtain ⟨R₂, run₂⟩ : ∃ R₂, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) value = .ok (.map R₂) := by
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) value with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapB
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapB
          exact ⟨_, rfl⟩
      obtain ⟨b, rb, eq⟩ := law depth' hK (by simpa using hg) R run u R₂ ru run₂
      simp only [Lynx.apply_eq, «tuple_insert_lower:ensures/5»]
      simp [run, ru, run₂, rb, eq, Lynx.Term.true]
      """
    )

    law(tuple_replace_upper(tuple, index, value, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and arrows_gradual?(value, {depth, node}) and
          not Descr.empty?(value) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and is_map(Descr.tuple_replace_at(tuple, index, value)) and
          is_map(
            Descr.tuple_replace_at(Descr.upper_bound(tuple), index, Descr.upper_bound(value))
          ),
      ensures:
        Descr.equal?(
          Descr.upper_bound(Descr.tuple_replace_at(tuple, index, value)),
          Descr.tuple_replace_at(Descr.upper_bound(tuple), index, Descr.upper_bound(value))
        ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels and the value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_replace_upper:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the deletion gives one map from a bound on, named before a deep invariant covering the
      -- insertion into it; its upper bound holds the tuples of the upper bound with an element replaced.
      obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hi⟩, hi0⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_replace_upper canonical_node rn d canonical_tuple canonical_value i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_replace_upper:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨hg, hgv⟩, -⟩, -⟩, -⟩, -⟩, hmap⟩, hmapB⟩ := r
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map R) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨u, ru⟩ : ∃ u, Elixir.Module.Types.Descr.«upper_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok u := by
        cases h : Elixir.Module.Types.Descr.«upper_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok u => exact ⟨u, rfl⟩
      rw [ru, Lynx.Except.ok_bind] at hmapB
      obtain ⟨uv, ruv⟩ : ∃ uv, Elixir.Module.Types.Descr.«upper_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value = .ok uv := by
        cases h : Elixir.Module.Types.Descr.«upper_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') value with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok u => exact ⟨u, rfl⟩
      rw [ruv, Lynx.Except.ok_bind] at hmapB
      obtain ⟨R₂, run₂⟩ : ∃ R₂, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) uv = .ok (.map R₂) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) uv with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapB
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapB
          exact ⟨_, rfl⟩
      obtain ⟨b, rb, eq⟩ := law depth' hK (by simpa using hg) (by simpa using hgv) R run u uv R₂ ru ruv run₂
      simp only [Lynx.apply_eq, «tuple_replace_upper:ensures/5»]
      simp [run, ru, ruv, run₂, rb, eq, Lynx.Term.true]
      """
    )

    law(tuple_replace_lower(tuple, index, value, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          not Descr.empty?(value) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and is_map(Descr.tuple_replace_at(tuple, index, value)) and
          is_map(Descr.tuple_replace_at(Descr.lower_bound(tuple), index, value)),
      ensures:
        Descr.equal?(
          Descr.lower_bound(Descr.tuple_replace_at(tuple, index, value)),
          Descr.tuple_replace_at(Descr.lower_bound(tuple), index, value)
        ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels and the value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_replace_lower:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the deletion gives one map from a bound on, named before a deep invariant covering the
      -- insertion into it; its lower bound holds the tuples of the lower bound with an element replaced.
      obtain ⟨⟨⟨⟨⟨⟨⟨-, hgv⟩, -⟩, -⟩, hi⟩, hi0⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_replace_lower canonical_node rn d canonical_tuple canonical_value
        (by simpa using hgv) i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_replace_lower:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, -⟩, -⟩, hmap⟩, hmapB⟩ := r
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map R) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨u, ru⟩ : ∃ u, Elixir.Module.Types.Descr.«lower_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok u := by
        cases h : Elixir.Module.Types.Descr.«lower_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok u => exact ⟨u, rfl⟩
      rw [ru, Lynx.Except.ok_bind] at hmapB
      obtain ⟨R₂, run₂⟩ : ∃ R₂, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) value = .ok (.map R₂) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) value with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapB
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapB
          exact ⟨_, rfl⟩
      obtain ⟨b, rb, eq⟩ := law depth' hK (by simpa using hg) R run u R₂ ru run₂
      simp only [Lynx.apply_eq, «tuple_replace_lower:ensures/5»]
      simp [run, ru, run₂, rb, eq, Lynx.Term.true]
      """
    )

    law(tuple_delete_upper(tuple, index, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and is_map(Descr.tuple_delete_at(tuple, index)) and
          is_map(Descr.tuple_delete_at(Descr.upper_bound(tuple), index)),
      ensures:
        Descr.equal?(
          Descr.upper_bound(Descr.tuple_delete_at(tuple, index)),
          Descr.tuple_delete_at(Descr.upper_bound(tuple), index)
        ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_delete_upper:requires/4», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: three deep invariants (named before they are chosen) cover the intersection of the
      -- dynamic part with the long enough tuples, the deletions, and the deletions from the bounds.
      obtain ⟨⟨⟨⟨-, hi⟩, hi0⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_delete_upper canonical_node rn (d + 1) canonical_tuple i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_delete_upper:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hmap⟩, hmapB⟩ := r
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) = .ok (.map R) := by
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨u, ru⟩ : ∃ u, Elixir.Module.Types.Descr.«upper_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok u := by
        cases h : Elixir.Module.Types.Descr.«upper_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok u => exact ⟨u, rfl⟩
      rw [ru, Lynx.Except.ok_bind] at hmapB
      obtain ⟨R₂, run₂⟩ : ∃ R₂, Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) = .ok (.map R₂) := by
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapB
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapB
          exact ⟨_, rfl⟩
      obtain ⟨b, rb, eq⟩ := law depth' hK (by simpa using hg) R run u R₂ ru run₂
      simp only [Lynx.apply_eq, «tuple_delete_upper:ensures/4»]
      simp [run, ru, run₂, rb, eq, Lynx.Term.true]
      """
    )

    law(tuple_delete_lower(tuple, index, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and is_map(Descr.tuple_delete_at(tuple, index)) and
          is_map(Descr.tuple_delete_at(Descr.lower_bound(tuple), index)),
      ensures:
        Descr.equal?(
          Descr.lower_bound(Descr.tuple_delete_at(tuple, index)),
          Descr.tuple_delete_at(Descr.lower_bound(tuple), index)
        ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_delete_lower:requires/4», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: three deep invariants (named before they are chosen) cover the intersection of the
      -- dynamic part with the long enough tuples, the deletions, and the deletions from the bounds.
      obtain ⟨⟨⟨⟨-, hi⟩, hi0⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_delete_lower canonical_node rn (d + 1) canonical_tuple i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_delete_lower:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hmap⟩, hmapB⟩ := r
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) = .ok (.map R) := by
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨u, ru⟩ : ∃ u, Elixir.Module.Types.Descr.«lower_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok u := by
        cases h : Elixir.Module.Types.Descr.«lower_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok u => exact ⟨u, rfl⟩
      rw [ru, Lynx.Except.ok_bind] at hmapB
      obtain ⟨R₂, run₂⟩ : ∃ R₂, Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) = .ok (.map R₂) := by
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) with
        | error _ => rw [h] at hmapB; cases hmapB
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmapB
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmapB
          exact ⟨_, rfl⟩
      obtain ⟨b, rb, eq⟩ := law depth' hK (by simpa using hg) R run u R₂ ru run₂
      simp only [Lynx.apply_eq, «tuple_delete_lower:ensures/4»]
      simp [run, ru, run₂, rb, eq, Lynx.Term.true]
      """
    )

    law(tuple_fetch_upper(tuple, index, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and match?({_, _}, Descr.tuple_fetch(tuple, index)) and
          match?({_, _}, Descr.tuple_fetch(Descr.upper_bound(tuple), index)),
      ensures:
        elem(Descr.tuple_fetch(tuple, index), 0) ==
          elem(Descr.tuple_fetch(Descr.upper_bound(tuple), index), 0) and
          Descr.equal?(
            Descr.upper_bound(elem(Descr.tuple_fetch(tuple, index), 1)),
            elem(Descr.tuple_fetch(Descr.upper_bound(tuple), index), 1)
          ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_fetch_upper:requires/4», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the fetches from both parts climb the leveled classes of the node's group, and their
      -- union one more; its upper bound is the fetch from the upper bound, which holds only tuples long enough.
      obtain ⟨⟨⟨⟨-, hi⟩, hi0⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_fetch_upper canonical_node rn (d + 1) canonical_tuple i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_fetch_upper:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hf⟩, hfU⟩ := r
      obtain ⟨fl, ty, run⟩ : ∃ fl ty, Elixir.Module.Types.Descr.«tuple_fetch/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) = .ok (.tuple #[fl, ty]) := by
        cases h : Elixir.Module.Types.Descr.«tuple_fetch/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) with
        | error _ => rw [h] at hf; cases hf
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hf
          split at hf
          · rename_i a b; exact ⟨a, b, rfl⟩
          · simp at hf
      obtain ⟨u, ru⟩ : ∃ u, Elixir.Module.Types.Descr.«upper_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok u := by
        cases h : Elixir.Module.Types.Descr.«upper_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hfU; cases hfU
        | ok u => exact ⟨u, rfl⟩
      rw [ru, Lynx.Except.ok_bind] at hfU
      obtain ⟨fl₂, ty₂, run₂⟩ : ∃ fl ty, Elixir.Module.Types.Descr.«tuple_fetch/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) = .ok (.tuple #[fl, ty]) := by
        cases h : Elixir.Module.Types.Descr.«tuple_fetch/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) with
        | error _ => rw [h] at hfU; cases hfU
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hfU
          split at hfU
          · rename_i a b; exact ⟨a, b, rfl⟩
          · simp at hfU
      obtain ⟨ty', u', ty₂', uty, run', ru', run₂', ruty, eq⟩ := law depth' hK (by simpa using hg) ⟨fl, ty, run⟩
        ⟨u, fl₂, ty₂, ru, run₂⟩
      simp only [Lynx.apply_eq, «tuple_fetch_upper:ensures/4»]
      simp [run', ru', run₂', ruty, eq, Erlang.erlang.«element/2», Erlang.erlang.«==/2», Lynx.Except.andAlso,
        Lynx.Term.true]
      """
    )

    law(tuple_fetch_lower(tuple, index, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and match?({_, _}, Descr.tuple_fetch(tuple, index)) and
          match?({_, _}, Descr.tuple_fetch(Descr.lower_bound(tuple), index)),
      ensures:
        (elem(Descr.tuple_fetch(tuple, index), 0) or
           not elem(Descr.tuple_fetch(Descr.lower_bound(tuple), index), 0)) and
          Descr.equal?(
            Descr.lower_bound(elem(Descr.tuple_fetch(tuple, index), 1)),
            elem(Descr.tuple_fetch(Descr.lower_bound(tuple), index), 1)
          ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_fetch_lower:requires/4», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the fetches from both parts climb the leveled classes of the node's group, and their
      -- union one more; its lower bound is the fetch from the lower bound.
      obtain ⟨⟨⟨⟨-, hi⟩, hi0⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_fetch_lower canonical_node rn (d + 1) canonical_tuple i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_fetch_lower:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hf⟩, hfU⟩ := r
      obtain ⟨fl, ty, run⟩ : ∃ fl ty, Elixir.Module.Types.Descr.«tuple_fetch/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) = .ok (.tuple #[fl, ty]) := by
        cases h : Elixir.Module.Types.Descr.«tuple_fetch/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) with
        | error _ => rw [h] at hf; cases hf
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hf
          split at hf
          · rename_i a b; exact ⟨a, b, rfl⟩
          · simp at hf
      obtain ⟨u, ru⟩ : ∃ u, Elixir.Module.Types.Descr.«lower_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok u := by
        cases h : Elixir.Module.Types.Descr.«lower_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hfU; cases hfU
        | ok u => exact ⟨u, rfl⟩
      rw [ru, Lynx.Except.ok_bind] at hfU
      obtain ⟨fl₂, ty₂, run₂⟩ : ∃ fl ty, Elixir.Module.Types.Descr.«tuple_fetch/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) = .ok (.tuple #[fl, ty]) := by
        cases h : Elixir.Module.Types.Descr.«tuple_fetch/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u (.integer i) with
        | error _ => rw [h] at hfU; cases hfU
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hfU
          split at hfU
          · rename_i a b; exact ⟨a, b, rfl⟩
          · simp at hfU
      obtain ⟨o, ty', u', ty₂', uty, run', ru', run₂', ruty, eq⟩ := law depth' hK (by simpa using hg) ⟨fl, ty, run⟩
        ⟨u, fl₂, ty₂, ru, run₂⟩
      simp only [Lynx.apply_eq, «tuple_fetch_lower:ensures/4»]
      cases o <;> simp [run', ru', run₂', ruty, eq, boolAtom, Erlang.erlang.«element/2», Erlang.erlang.«not/1»,
        Lynx.Except.orElse, Lynx.Except.andAlso, Lynx.Term.true]
      """
    )

    law(tuple_values_upper(tuple, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and
          Descr.tuple_values(tuple) != :badtuple and
          Descr.tuple_values(Descr.upper_bound(tuple)) != :badtuple,
      ensures:
        Descr.equal?(
          Descr.upper_bound(Descr.tuple_values(tuple)),
          Descr.tuple_values(Descr.upper_bound(tuple))
        ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_values_upper:requires/3», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the values of both parts climb the leveled classes of the node's group, and their union
      -- one more; its bounds are the values of the bounds.
      obtain ⟨K, law⟩ := Nest.g_values_upper canonical_node rn (d + 1) canonical_tuple
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_values_upper:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨hg, -⟩, hv⟩, hvU⟩ := r
      obtain ⟨r₀, run₀, nb₀⟩ : ∃ r, Elixir.Module.Types.Descr.«tuple_values/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok r ∧ r ≠ .atom "badtuple" := by
        cases h : Elixir.Module.Types.Descr.«tuple_values/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hv; cases hv
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hv
          refine ⟨r, rfl, fun e => ?_⟩
          subst e; simp [Erlang.erlang.«/=/2»] at hv
      obtain ⟨u₀, ru₀⟩ : ∃ u, Elixir.Module.Types.Descr.«upper_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok u := by
        cases h : Elixir.Module.Types.Descr.«upper_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hvU; cases hvU
        | ok u => exact ⟨u, rfl⟩
      rw [ru₀, Lynx.Except.ok_bind] at hvU
      obtain ⟨r₂, run₂, nb₂⟩ : ∃ r, Elixir.Module.Types.Descr.«tuple_values/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u₀ = .ok r ∧ r ≠ .atom "badtuple" := by
        cases h : Elixir.Module.Types.Descr.«tuple_values/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u₀ with
        | error _ => rw [h] at hvU; cases hvU
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hvU
          refine ⟨r, rfl, fun e => ?_⟩
          subst e; simp [Erlang.erlang.«/=/2»] at hvU
      obtain ⟨r, ur, u, r₃, run, rur, ru, run₃, eq⟩ := law depth' hK (by simpa using hg) ⟨r₀, run₀, nb₀⟩
        ⟨u₀, r₂, ru₀, run₂, nb₂⟩
      simp only [Lynx.apply_eq, «tuple_values_upper:ensures/3»]
      simp [run, rur, ru, run₃, eq, Lynx.Term.true]
      """
    )

    law(tuple_values_lower(tuple, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and
          Descr.tuple_values(tuple) != :badtuple and
          Descr.tuple_values(Descr.lower_bound(tuple)) != :badtuple,
      ensures:
        Descr.equal?(
          Descr.lower_bound(Descr.tuple_values(tuple)),
          Descr.tuple_values(Descr.lower_bound(tuple))
        ),
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_values_lower:requires/3», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the values of both parts climb the leveled classes of the node's group, and their union
      -- one more; its bounds are the values of the bounds.
      obtain ⟨K, law⟩ := Nest.g_values_lower canonical_node rn (d + 1) canonical_tuple
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_values_lower:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨hg, -⟩, hv⟩, hvU⟩ := r
      obtain ⟨r₀, run₀, nb₀⟩ : ∃ r, Elixir.Module.Types.Descr.«tuple_values/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok r ∧ r ≠ .atom "badtuple" := by
        cases h : Elixir.Module.Types.Descr.«tuple_values/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hv; cases hv
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hv
          refine ⟨r, rfl, fun e => ?_⟩
          subst e; simp [Erlang.erlang.«/=/2»] at hv
      obtain ⟨u₀, ru₀⟩ : ∃ u, Elixir.Module.Types.Descr.«lower_bound/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok u := by
        cases h : Elixir.Module.Types.Descr.«lower_bound/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hvU; cases hvU
        | ok u => exact ⟨u, rfl⟩
      rw [ru₀, Lynx.Except.ok_bind] at hvU
      obtain ⟨r₂, run₂, nb₂⟩ : ∃ r, Elixir.Module.Types.Descr.«tuple_values/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u₀ = .ok r ∧ r ≠ .atom "badtuple" := by
        cases h : Elixir.Module.Types.Descr.«tuple_values/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') u₀ with
        | error _ => rw [h] at hvU; cases hvU
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hvU
          refine ⟨r, rfl, fun e => ?_⟩
          subst e; simp [Erlang.erlang.«/=/2»] at hvU
      obtain ⟨r, ur, u, r₃, run, rur, ru, run₃, eq⟩ := law depth' hK (by simpa using hg) ⟨r₀, run₀, nb₀⟩
        ⟨u₀, r₂, ru₀, run₂, nb₂⟩
      simp only [Lynx.apply_eq, «tuple_values_lower:ensures/3»]
      simp [run, rur, ru, run₃, eq, Lynx.Term.true]
      """
    )

    law(map_get_fetch_key(map, key, depth, node),
      requires:
        arrows_static?(map, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_atom(key),
      ensures:
        case {Descr.map_get(map, Descr.atom([key])), Descr.map_fetch_key(map, key)} do
          {{:ok, got}, {_, fetched}} ->
            Descr.equal?(got, fetched)

          {{:ok, _}, :badkey} ->
            not Descr.subtype?(map, Descr.open_map([{key, {Descr.term(), false}}]))

          {:error, :badkey} ->
            true

          {:badmap, :badmap} ->
            true

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on.
      simp only [«map_get_fetch_key:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨hs, hd⟩, hi⟩ := requires
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec hd
      -- Any recursive node: the key split is the same at every call depth, and both folds climb the leveled classes
      -- of the node's group.
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_get_fetch_key canonical_node rn d canonical_map (by simpa using hs) a
      refine ⟨K, fun depth' hm => ?_⟩
      obtain ⟨A, gres, fres, rA, grun, frun, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨T, O, rfl, rfl, rom, sub⟩ |
        ⟨T, e, rfl, rfl, eq⟩⟩ := law depth' hm
      all_goals simp only [Lynx.apply_eq, «map_get_fetch_key:ensures/4»]
      · simp [rA, grun, frun, Lynx.Term.true]
      · simp [rA, grun, frun, Lynx.Term.true]
      · simp [rA, grun, frun, Elixir.Module.Types.Descr.«term/0», rom, sub, Erlang.erlang.«not/1», Lynx.Term.true]
      · simp [rA, grun, frun, eq, Lynx.Term.true]
      """
    )

    law(map_get_sound(map, atoms, kinds, depth, node),
      requires:
        arrows_static?(map, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and keys?(atoms, kinds) and
          match?({:ok, _}, Descr.map_get(map, key_type(atoms, kinds))),
      ensures:
        Descr.subtype?(
          map,
          keys_hold(atoms, kinds, elem(Descr.map_get(map, key_type(atoms, kinds)), 1))
        ),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the precondition from its
      -- own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_get_sound:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the key split is the same at every call depth, the fold climbs the leveled classes of the
      -- node's group, and `keys_hold/3` intersects open maps over them.
      obtain ⟨⟨⟨hs, -⟩, hk⟩, -⟩ := checked
      obtain ⟨as, ks, rfl, rfl, ha, hks⟩ := Nest.keys_ok hk
      obtain ⟨K, law⟩ := Nest.g_get_sound canonical_node rn d canonical_map (by simpa using hs) as ks ha hks
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have hg := requires depth' hb
      simp only [Lynx.apply_eq, «map_get_sound:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at hg
      obtain ⟨-, hg⟩ := hg
      obtain ⟨Y, res, rY, run, rfl | rfl | ⟨T, H, rfl, rH, sub⟩⟩ := law depth' hm
      · rw [rY, Lynx.Except.ok_bind, run] at hg; simp at hg
      · rw [rY, Lynx.Except.ok_bind, run] at hg; simp at hg
      simp only [Lynx.apply_eq, «map_get_sound:ensures/5»]
      simp [rY, run, Erlang.erlang.«element/2», rH, sub, Lynx.Term.true]
      """
    )

    law(map_get_least(map, atoms, kinds, value, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          keys?(atoms, kinds) and match?({:ok, _}, Descr.map_get(map, key_type(atoms, kinds))) and
          Descr.subtype?(map, keys_hold(atoms, kinds, value)),
      ensures: Descr.subtype?(elem(Descr.map_get(map, key_type(atoms, kinds)), 1), value),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and the value `d`, so the proofs run from the bound of level `d + 1` on, and
      -- the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_get_least:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the key split is the same at every call depth, the fold climbs the leveled classes of the
      -- node's group, and `keys_hold/3` of the value intersects open maps over them.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨⟨⟨⟨⟨ht, hel⟩, -⟩, hk⟩, -⟩, -⟩ := checked
      have ht : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using ht
      obtain ⟨as, ks, rfl, rfl, ha, hks⟩ := Nest.keys_ok hk
      obtain ⟨K, law⟩ := Nest.g_get_least canonical_node rn d canonical_map canonical_value ht hel as ks ha hks
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_get_least:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hg⟩, hsub⟩ := r
      obtain ⟨Y, res, rY, run, rfl | rfl | ⟨T, H, rfl, rH, sub⟩⟩ := law depth' hm
      · rw [rY, Lynx.Except.ok_bind, run] at hg; simp at hg
      · rw [rY, Lynx.Except.ok_bind, run] at hg; simp at hg
      rw [rH, Lynx.Except.ok_bind] at hsub
      simp only [Lynx.apply_eq, «map_get_least:ensures/6»]
      simp [rY, run, Erlang.erlang.«element/2», sub hsub]
      """
    )

    law(map_get_error(map, atoms, kinds, depth, node),
      requires:
        arrows_static?(map, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and keys?(atoms, kinds) and
          Descr.subtype?(map, Descr.open_map()) and not Descr.empty?(map),
      ensures:
        Descr.map_get(map, key_type(atoms, kinds)) == :error ==
          Descr.subtype?(map, keys_hold(atoms, kinds, Descr.none())),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on, and the precondition from its
      -- own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_get_error:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the key split is the same at every call depth, the fold climbs the leveled classes of the
      -- node's group, and `keys_hold/3` of `none()` intersects open maps over them.
      obtain ⟨⟨⟨⟨hs, -⟩, hk⟩, -⟩, -⟩ := checked
      obtain ⟨as, ks, rfl, rfl, ha, hks⟩ := Nest.keys_ok hk
      obtain ⟨K, law⟩ := Nest.g_get_error canonical_node rn d canonical_map (by simpa using hs) as ks ha hks
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_get_error:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at r
      obtain ⟨⟨-, hmap⟩, hne⟩ := r
      rw [show Elixir.Module.Types.Descr.«open_map/0» = .ok Nest.gMapTop from rfl, Lynx.Except.ok_bind] at hmap
      obtain ⟨eb, reb⟩ : ∃ eb, Elixir.Module.Types.Descr.«empty?/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map = .ok eb := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map with
        | error _ => rw [h] at hne; cases hne
        | ok r => exact ⟨r, rfl⟩
      rw [reb, Lynx.Except.ok_bind] at hne
      have ef : eb = .atom "false" := by
        revert hne
        unfold Erlang.erlang.«not/1»
        split <;> intro h <;> first | rfl | (simp at h)
      subst ef
      obtain ⟨Y, res, H, s, rY, run, rH, sub, ⟨rfl, rfl⟩ | ⟨rfl, T, rfl⟩⟩ := law depth' hm hmap reb
      all_goals simp only [Lynx.apply_eq, «map_get_error:ensures/5»]
      all_goals simp [rY, run, Erlang.erlang.«==/2», Elixir.Module.Types.Descr.«none/0», rH, sub, Lynx.Term.true,
        boolAtom]
      """
    )

    law(map_get_badmap(map, atoms, kinds, depth, node),
      requires:
        arrows_static?(map, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and keys?(atoms, kinds),
      ensures:
        Descr.map_get(map, key_type(atoms, kinds)) == :badmap ==
          not (Descr.subtype?(map, Descr.open_map()) and not Descr.empty?(map)),
      proof: ~LEAN"""
      -- The types nest at most `d` levels, so the proofs run from the bound of level `d` on.
      simp only [«map_get_badmap:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨hs, hd⟩, hk⟩ := requires
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec hd
      -- Any recursive node: the key split is the same at every call depth, and the fold climbs the leveled classes
      -- of the node's group.
      obtain ⟨as, ks, rfl, rfl, ha, hks⟩ := Nest.keys_ok hk
      obtain ⟨K, law⟩ := Nest.g_get_badmap canonical_node rn d canonical_map (by simpa using hs) as ks ha hks
      refine ⟨K, fun depth' hm => ?_⟩
      obtain ⟨Y, res, s, e, rY, run, sub, emp, ⟨rfl, h⟩ | ⟨hr, rfl, rfl⟩⟩ := law depth' hm
      all_goals simp only [Lynx.apply_eq, «map_get_badmap:ensures/5»]
      · cases s <;> cases e <;> simp_all [rY, run, Erlang.erlang.«==/2», sub, emp, Erlang.erlang.«not/1»,
          Lynx.Term.true, boolAtom, show Elixir.Module.Types.Descr.«open_map/0» = .ok Nest.gMapTop from rfl]
      · rcases hr with rfl | ⟨T, rfl⟩ <;>
          simp [rY, run, Erlang.erlang.«==/2», sub, emp, Erlang.erlang.«not/1», Lynx.Term.true, boolAtom,
            show Elixir.Module.Types.Descr.«open_map/0» = .ok Nest.gMapTop from rfl]
      """
    )

    law(map_to_list_atom(map, key, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and is_atom(key) and
          match?({:ok, _}, Descr.map_to_list(map)) and
          match?({:ok, _}, Descr.map_get(map, Descr.atom([key]))),
      ensures:
        Descr.subtype?(
          Descr.non_empty_list(
            Descr.tuple([Descr.atom([key]), elem(Descr.map_get(map, Descr.atom([key])), 1)])
          ),
          elem(Descr.map_to_list(map), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and its lists `d + 2`, so the proofs run from the bound of level `d + 2` on,
      -- and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_to_list_atom:requires/4», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the pairs of the maps climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have hs : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using checked.1.1.1.1
      obtain ⟨a, rfl⟩ : ∃ a : String, key = .atom a := by
        have hi := checked.1.1.2
        cases key <;> simp [Erlang.erlang.«is_atom/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨K, law⟩ := Nest.g_tolist_atom canonical_node rn (d + 1) canonical_map hs a
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_to_list_atom:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hl⟩, hg⟩ := r
      have one := Nest.atom_one a
      simp only [Lynx.Term.list] at one
      rw [one, Lynx.Except.ok_bind] at hg
      obtain ⟨res, run, rfl | ⟨T, rfl, res', run', rfl | rfl | ⟨G, P, Lq, rfl, rP, rL, sub⟩⟩⟩ := law depth' hm
      · rw [run] at hl; simp at hl
      · rw [run'] at hg; simp at hg
      · rw [run'] at hg; simp at hg
      simp only [Lynx.apply_eq, «map_to_list_atom:ensures/4»]
      simp [one, run', Erlang.erlang.«element/2», rP, rL, run, sub, Lynx.Term.true]
      """
    )

    law(map_to_list_kind(map, kind, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and keys?([], [kind]) and
          kind != :atom and
          match?({:ok, _}, Descr.map_to_list(map)) and
          match?({:ok, _}, Descr.map_get(map, key_type([], [kind]))),
      ensures:
        Descr.subtype?(
          Descr.non_empty_list(
            Descr.tuple([key_type([], [kind]), elem(Descr.map_get(map, key_type([], [kind])), 1)])
          ),
          elem(Descr.map_to_list(map), 1)
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and its lists `d + 2`, so the proofs run from the bound of level `d + 2` on,
      -- and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_to_list_kind:requires/4», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the pairs of the maps climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have hs : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using checked.1.1.1.1.1
      obtain ⟨as, ks, eas, eks, -, hks⟩ := Nest.keys_ok checked.1.1.1.2
      have eas := list_inj (l := []) eas
      subst eas
      have eks := list_inj eks
      subst eks
      obtain ⟨kd, mkd, rfl⟩ := hks _ List.mem_cons_self
      have nkd : kd ≠ "atom" := fun e => by subst e; simp [Erlang.erlang.«/=/2»] at checked
      obtain ⟨kk, rfl⟩ := Nest.domKind_of mkd nkd
      obtain ⟨K, law⟩ := Nest.g_tolist_kind canonical_node rn (d + 1) canonical_map hs kk
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_to_list_kind:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hl⟩, hg⟩ := r
      obtain ⟨res, Y, rY, run, rest⟩ := law depth' hm
      have rY : «key_type/2» (D depth') .nil (Lynx.Term.list [.atom (Nest.domKind kk)]) = .ok (.map Y) := by
        simpa [Lynx.Term.list] using rY
      rcases rest with rfl | ⟨T, rfl, res', run', rfl | rfl | ⟨G, P, Lq, rfl, rP, rL, sub⟩⟩
      · rw [run] at hl; simp at hl
      · rw [rY, Lynx.Except.ok_bind, run'] at hg; simp at hg
      · rw [rY, Lynx.Except.ok_bind, run'] at hg; simp at hg
      simp only [Lynx.apply_eq, «map_to_list_kind:ensures/4»]
      simp [rY, run', Erlang.erlang.«element/2», rP, rL, run, sub, Lynx.Term.true]
      """
    )

    law(map_to_list_values(map, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and
          match?({:ok, _}, Descr.map_to_list(map)) and
          match?({:ok, _}, Descr.map_get(map, Descr.term())),
      ensures:
        Descr.subtype?(
          elem(Descr.map_to_list(map), 1),
          Descr.list(Descr.tuple([Descr.term(), elem(Descr.map_get(map, Descr.term()), 1)]))
        ),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and its lists `d + 2`, so the proofs run from the bound of level `d + 2` on,
      -- and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_to_list_values:requires/3», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the pairs of the maps climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have hs : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using checked.1.1.1
      obtain ⟨K, law⟩ := Nest.g_tolist_values canonical_node rn (d + 1) canonical_map hs
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_to_list_values:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hl⟩, hg⟩ := r
      have tm : Elixir.Module.Types.Descr.«term/0» = .ok (.atom "term") := rfl
      rw [tm, Lynx.Except.ok_bind] at hg
      obtain ⟨res, run, rfl | ⟨T, rfl, res', run', rfl | rfl | ⟨G, P, Lq, rfl, rP, rL, sub⟩⟩⟩ := law depth' hm
      · rw [run] at hl; simp at hl
      · rw [run'] at hg; simp at hg
      · rw [run'] at hg; simp at hg
      simp only [Lynx.apply_eq, «map_to_list_values:ensures/3»]
      simp [run, Erlang.erlang.«element/2», tm, run', rP, rL, sub, Lynx.Term.true]
      """
    )

    law(map_to_list_empty(map, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and
          match?({:ok, _}, Descr.map_to_list(map)),
      ensures:
        Descr.subtype?(elem(Descr.map_to_list(map), 1), Descr.empty_list()) ==
          Descr.subtype?(map, Descr.empty_map()),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and its lists `d + 2`, so the proofs run from the bound of level `d + 2` on,
      -- and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_to_list_empty:requires/3», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.2
      -- Any recursive node: the pairs of the maps climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have hs : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using checked.1.1
      obtain ⟨K, law⟩ := Nest.g_tolist_empty canonical_node rn (d + 1) canonical_map hs
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_to_list_empty:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨-, hl⟩ := r
      obtain ⟨res, run, rfl | ⟨T, s, rfl, s₁, s₂⟩⟩ := law depth' hm
      · rw [run] at hl; simp at hl
      simp only [Lynx.apply_eq, «map_to_list_empty:ensures/3»]
      have el : Elixir.Module.Types.Descr.«empty_list/0» = .ok Nest.nilT := rfl
      cases s <;> simp [run, Erlang.erlang.«element/2», el, s₁, Nest.emptyMap_run, s₂, Erlang.erlang.«==/2»,
        Erlang.erlang.«not/1», Lynx.Term.true, boolAtom]
      """
    )

    law(map_to_list_nil(map, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and
          match?({:ok, _}, Descr.map_to_list(map)),
      ensures:
        Descr.subtype?(Descr.empty_list(), elem(Descr.map_to_list(map), 1)) ==
          not Descr.disjoint?(map, Descr.empty_map()),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels and its lists `d + 2`, so the proofs run from the bound of level `d + 2` on,
      -- and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_to_list_nil:requires/3», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.2
      -- Any recursive node: the pairs of the maps climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have hs : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using checked.1.1
      obtain ⟨K, law⟩ := Nest.g_tolist_nil canonical_node rn (d + 1) canonical_map hs
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_to_list_nil:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨-, hl⟩ := r
      obtain ⟨res, run, rfl | ⟨T, s, rfl, s₁, s₂⟩⟩ := law depth' hm
      · rw [run] at hl; simp at hl
      simp only [Lynx.apply_eq, «map_to_list_nil:ensures/3»]
      have el : Elixir.Module.Types.Descr.«empty_list/0» = .ok Nest.nilT := rfl
      cases s <;> simp [run, Erlang.erlang.«element/2», el, s₁, Nest.emptyMap_run, s₂, Erlang.erlang.«==/2»,
        Erlang.erlang.«not/1», Lynx.Term.true, boolAtom]
      """
    )

    law(map_to_list_badmap(map, depth, node),
      requires:
        arrows_static?(map, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        Descr.map_to_list(map) == :badmap ==
          not (Descr.subtype?(map, Descr.open_map()) and not Descr.empty?(map)),
      proof: ~LEAN"""
      -- The map nests at most `d + 1` levels, so the proofs run from the bound of level `d + 1` on.
      simp only [«map_to_list_badmap:requires/3», Lynx.Term.true] at requires
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at requires; cases requires
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨hs, hd⟩ := requires
      simp only [Lynx.Except.andAlso_eq_true] at hd
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec hd
      -- Any recursive node: the pairs of the maps climb the leveled classes of the node's group.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have hs : «arrows_static?/2» map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using hs
      obtain ⟨K, law⟩ := Nest.g_tolist_badmap canonical_node rn (d + 1) canonical_map hs
      refine ⟨K, fun depth' hm => ?_⟩
      obtain ⟨res, s, e, run, sub, emp, ⟨rfl, h⟩ | ⟨⟨T, rfl⟩, rfl, rfl⟩⟩ := law depth' hm
      all_goals simp only [Lynx.apply_eq, «map_to_list_badmap:ensures/3»]
      · cases s <;> cases e <;> simp_all [run, Erlang.erlang.«==/2», sub, emp, Erlang.erlang.«not/1»,
          Lynx.Term.true, boolAtom, show Elixir.Module.Types.Descr.«open_map/0» = .ok Nest.gMapTop from rfl]
      · simp [run, Erlang.erlang.«==/2», sub, emp, Erlang.erlang.«not/1», Lynx.Term.true, boolAtom,
          show Elixir.Module.Types.Descr.«open_map/0» = .ok Nest.gMapTop from rfl]
      """
    )

    law(map_constructor_closed_open(pairs, depth, node),
      requires:
        map_pairs?(pairs, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures: Descr.subtype?(Descr.closed_map(pairs), Descr.open_map(pairs)),
      proof: ~LEAN"""
      simp only [«map_constructor_closed_open:requires/3», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨hp, hd⟩ := requires
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec hd
      -- Any recursive node: the pairs are pairs of types with arrows of the node's group.
      obtain ⟨K, run⟩ := Nest.g_ctor_closed_open canonical_node rn d canonical_pairs hp
      refine ⟨K + 1, fun depth' deep => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, depth' = m + 1 := ⟨depth' - 1, by omega⟩
      simp only [Lynx.apply_eq]
      exact run m (by omega) _
      """
    )

    law(map_constructor_atom(tag, pairs, key, depth, node),
      requires:
        tag in [:open, :closed] and map_pairs?(pairs, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_atom(key),
      ensures:
        Descr.subtype?(
          construct(tag, pairs),
          Descr.open_map([{key, atom_field(tag, pairs, key)}])
        ),
      proof: ~LEAN"""
      simp only [«map_constructor_atom:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true, Except.ok.injEq,
        Lynx.Except.orElse_eq_true] at requires
      obtain ⟨⟨⟨ht, hp⟩, hd⟩, hk⟩ := requires
      obtain ⟨s, rfl, hs⟩ := Nest.tag_ok ht
      obtain ⟨k, rfl⟩ := Nest.is_atom_true hk
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec hd
      -- Any recursive node: the pairs are pairs of types with arrows of the node's group.
      obtain ⟨K, run⟩ := Nest.g_ctor_atom canonical_node rn d hs canonical_pairs hp k
      refine ⟨K + 1, fun depth' deep => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, depth' = m + 1 := ⟨depth' - 1, by omega⟩
      simp only [Lynx.apply_eq]
      exact run m (by omega) _
      """
    )

    law(map_constructor_atom_least(tag, pairs, key, value, optional, depth, node),
      requires:
        tag in [:open, :closed] and map_pairs?(pairs, {depth, node}) and
          arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and is_atom(key) and
          is_boolean(optional) and not Descr.empty?(construct(tag, pairs)) and
          Descr.subtype?(construct(tag, pairs), Descr.open_map([{key, {value, optional}}])),
      ensures:
        Descr.subtype?(elem(atom_field(tag, pairs, key), 0), value) and
          (optional or not elem(atom_field(tag, pairs, key), 1)),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_constructor_atom_least:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Except.ok.injEq, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨⟨⟨⟨⟨⟨⟨ht, hp⟩, hv⟩, hd⟩, hk⟩, ho⟩, -⟩, -⟩ := checked
      obtain ⟨s, rfl, hs⟩ := Nest.tag_ok ht
      obtain ⟨k, rfl⟩ := Nest.is_atom_true hk
      obtain ⟨o, rfl⟩ := Nest.is_boolean_true ho
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec hd
      -- Any recursive node: the pairs and the value are types with arrows of the node's group.
      obtain ⟨K, run⟩ := Nest.g_ctor_atom_least canonical_node rn d hs canonical_pairs hp k canonical_value hv o
      refine ⟨max bound (K + 1), fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      obtain ⟨m, rfl⟩ : ∃ m, depth' = m + 1 := ⟨depth' - 1, by omega⟩
      have r := requires (m + 1) hb
      simp only [Lynx.apply_eq, «map_constructor_atom_least:requires/7», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at r
      obtain ⟨⟨-, r1⟩, r2⟩ := r
      simp only [Lynx.apply_eq]
      exact run m (by omega) r1 r2 _
      """
    )

    law(map_constructor_kind(tag, pairs, kind, depth, node),
      requires:
        tag in [:open, :closed] and map_pairs?(pairs, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and keys?([], [kind]) and
          kind != :atom,
      ensures:
        Descr.subtype?(
          construct(tag, pairs),
          Descr.open_map([{[kind], domain_value(tag, pairs, kind)}])
        ),
      proof: ~LEAN"""
      simp only [«map_constructor_kind:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true, Except.ok.injEq,
        Lynx.Except.orElse_eq_true] at requires
      obtain ⟨⟨⟨⟨ht, hp⟩, hd⟩, hk⟩, hn⟩ := requires
      obtain ⟨s, rfl, hs⟩ := Nest.tag_ok ht
      obtain ⟨-, ks, -, e, -, hks⟩ := Nest.keys_ok hk
      obtain rfl := list_inj e
      obtain ⟨k, mk, rfl⟩ := hks kind (by simp)
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec hd
      -- Any recursive node: the pairs are pairs of types with arrows of the node's group.
      obtain ⟨K, run⟩ := Nest.g_ctor_kind canonical_node rn d hs canonical_pairs hp mk (Nest.ne_atom_ok hn)
      refine ⟨K + 1, fun depth' deep => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, depth' = m + 1 := ⟨depth' - 1, by omega⟩
      simp only [Lynx.apply_eq]
      exact run m (by omega) _
      """
    )

    law(map_constructor_kind_least(tag, pairs, kind, value, depth, node),
      requires:
        tag in [:open, :closed] and map_pairs?(pairs, {depth, node}) and
          arrows_static?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and keys?([], [kind]) and
          kind != :atom and not Descr.empty?(construct(tag, pairs)) and
          Descr.subtype?(construct(tag, pairs), Descr.open_map([{[kind], value}])),
      ensures: Descr.subtype?(domain_value(tag, pairs, kind), value),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_constructor_kind_least:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Except.ok.injEq, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨⟨⟨⟨⟨⟨⟨ht, hp⟩, hv⟩, hd⟩, hk⟩, hn⟩, -⟩, -⟩ := checked
      obtain ⟨s, rfl, hs⟩ := Nest.tag_ok ht
      obtain ⟨-, ks, -, e, -, hks⟩ := Nest.keys_ok hk
      obtain rfl := list_inj e
      obtain ⟨k, mk, rfl⟩ := hks kind (by simp)
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec hd
      -- Any recursive node: the pairs and the value are types with arrows of the node's group.
      obtain ⟨K, run⟩ := Nest.g_ctor_kind_least canonical_node rn d hs canonical_pairs hp mk (Nest.ne_atom_ok hn)
        canonical_value hv
      refine ⟨max bound (K + 1), fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      obtain ⟨m, rfl⟩ : ∃ m, depth' = m + 1 := ⟨depth' - 1, by omega⟩
      have r := requires (m + 1) hb
      simp only [Lynx.apply_eq, «map_constructor_kind_least:requires/6», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at r
      obtain ⟨⟨-, r1⟩, r2⟩ := r
      simp only [Lynx.apply_eq]
      exact run m (by omega) r1 r2 _
      """
    )

    law(fun_apply_subtype(fun, args, static?, depth, node),
      requires:
        arrows_static?(fun, {depth + 1, node}) and arguments?(args, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          match?({:ok, _}, Descr.fun_apply(fun, args, static?)),
      ensures: Descr.subtype?(fun, Descr.fun(args, elem(Descr.fun_apply(fun, args, static?), 1))),
      proof: ~LEAN"""
      -- The function nests at most `d + 1` levels and the arguments `d`, so the proofs run from the bound of level
      -- `d + 1` on, and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «fun_apply_subtype:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.2
      -- Any recursive node: the function and the arguments are types with arrows of the node's group, whose
      -- function checks are exact.
      rw [Erlang.erlang.«+/2_integers»] at hp
      cases hp
      have hf : «arrows_static?/2» «fun» (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using checked.1.1.1
      obtain ⟨l, rfl, hl⟩ := Nest.arguments_ok checked.1.1.2
      obtain ⟨B, law⟩ := Nest.group_apply_subtype_law canonical_node rn d (by assumption) hf
        (canon_list canonical_args) hl «static?»
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «fun_apply_subtype:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at requires
      obtain ⟨-, hok⟩ := requires
      obtain ⟨r, run⟩ : ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» (Lynx.Term.list l) «static?» =
          .ok (.tuple #[.atom "ok", r]) := by
        cases h : Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» (Lynx.Term.list l) «static?» with
        | error err => rw [h] at hok; cases hok
        | ok v =>
          rw [h, Lynx.Except.ok_bind] at hok
          split at hok
          · exact ⟨_, rfl⟩
          · simp at hok
      obtain ⟨F, rF, sub⟩ := law depth hB r run
      simp only [Lynx.apply_eq, «fun_apply_subtype:ensures/5»]
      simp [run, Erlang.erlang.«element/2», rF, sub, Lynx.Term.true]
      """
    )

    law(fun_apply_arity(fun, args, static?, depth, node),
      requires:
        arrows_static?(fun, {depth + 1, node}) and arguments?(args, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          match?({:ok, _}, Descr.fun_apply(fun, args, static?)),
      ensures: Descr.subtype?(fun, Descr.fun(length(args))),
      proof: ~LEAN"""
      -- The function nests at most `d + 1` levels and the arguments `d`, so the proofs run from the bound of level
      -- `d + 1` on, and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «fun_apply_arity:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.2
      -- Any recursive node: the function and the arguments are types with arrows of the node's group, whose
      -- function checks are exact.
      rw [Erlang.erlang.«+/2_integers»] at hp
      cases hp
      have hf : «arrows_static?/2» «fun» (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using checked.1.1.1
      obtain ⟨l, rfl, hl⟩ := Nest.arguments_ok checked.1.1.2
      obtain ⟨B, law⟩ := Nest.group_apply_arity_law canonical_node rn d (by assumption) hf
        (canon_list canonical_args) hl «static?»
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «fun_apply_arity:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at requires
      obtain ⟨-, hok⟩ := requires
      obtain ⟨r, run⟩ : ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» (Lynx.Term.list l) «static?» =
          .ok (.tuple #[.atom "ok", r]) := by
        cases h : Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» (Lynx.Term.list l) «static?» with
        | error err => rw [h] at hok; cases hok
        | ok v =>
          rw [h, Lynx.Except.ok_bind] at hok
          split at hok
          · exact ⟨_, rfl⟩
          · simp at hok
      have top := law depth hB r run
      simp only [Lynx.apply_eq, «fun_apply_arity:ensures/5»]
      simp [length_list, fun_arity_run, top, Lynx.Term.true]
      """
    )

    law(fun_apply_domain(fun, args, static?, depth, node),
      requires:
        arrows_static?(fun, {depth + 1, node}) and arguments?(args, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          inhabited?(args) and not Descr.empty?(fun) and
          Descr.subtype?(fun, Descr.fun(args, Descr.term())),
      ensures: match?({:ok, _}, Descr.fun_apply(fun, args, static?)),
      proof: ~LEAN"""
      -- The function nests at most `d + 1` levels and the arguments `d`, so the proofs run from the bound of level
      -- `d + 1` on, and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «fun_apply_domain:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the function and the arguments are types with arrows of the node's group, whose
      -- function checks are exact.
      rw [Erlang.erlang.«+/2_integers»] at hp
      cases hp
      have hf : «arrows_static?/2» «fun» (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using checked.1.1.1.1.1
      obtain ⟨l, rfl, hl⟩ := Nest.arguments_ok checked.1.1.1.1.2
      obtain ⟨B, law⟩ := Nest.group_apply_domain_law canonical_node rn d (by assumption) hf
        (canon_list canonical_args) hl «static?»
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «fun_apply_domain:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at requires
      obtain ⟨⟨⟨-, inh⟩, ne⟩, sub⟩ := requires
      obtain ⟨r, run⟩ := law depth hB inh ne sub
      simp only [Lynx.apply_eq, «fun_apply_domain:ensures/5»]
      simp [run, Lynx.Term.true]
      """
    )

    law(fun_apply_badfun(fun, args, static?, depth, node),
      requires:
        arrows_static?(fun, {depth + 1, node}) and arguments?(args, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          inhabited?(args) and (Descr.empty?(fun) or not Descr.subtype?(fun, Descr.fun())),
      ensures: Descr.fun_apply(fun, args, static?) == :badfun,
      proof: ~LEAN"""
      -- The function nests at most `d + 1` levels and the arguments `d`, so the proofs run from the bound of level
      -- `d + 1` on, and the precondition from its own bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «fun_apply_badfun:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the function and the arguments are types with arrows of the node's group, whose
      -- function checks are exact.
      rw [Erlang.erlang.«+/2_integers»] at hp
      cases hp
      have hf : «arrows_static?/2» «fun» (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
        simpa using checked.1.1.1.1
      obtain ⟨l, rfl, hl⟩ := Nest.arguments_ok checked.1.1.1.2
      obtain ⟨B, law⟩ := Nest.group_apply_badfun_law canonical_node rn d (by assumption) hf
        (canon_list canonical_args) hl «static?»
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «fun_apply_badfun:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at requires
      obtain ⟨⟨-, inh⟩, bad⟩ := requires
      have run := law depth hB inh bad
      simp only [Lynx.apply_eq, «fun_apply_badfun:ensures/5»]
      simp [run, Erlang.erlang.«==/2», Lynx.Term.true]
      """
    )

    law(fun_apply_sound(fun, args, static?, g, ss, depth, node),
      requires:
        arrows_gradual?(fun, {depth + 1, node}) and gradual_arguments?(args, {depth, node}) and
          is_boolean(static?) and
          arrows_static?(g, {depth + 1, node}) and arguments?(ss, {depth, node}) and (depth?(depth) and recursive_node?(node)) and
          materializes?(g, fun) and all_materialize?(ss, args) and
          match?({:ok, _}, Descr.fun_apply(fun, args, static?)) and
          match?({:ok, _}, Descr.fun_apply(g, ss, static?)),
      ensures:
        Descr.subtype?(
          elem(Descr.fun_apply(g, ss, static?), 1),
          Descr.upper_bound(elem(Descr.fun_apply(fun, args, static?), 1))
        ),
      proof: ~LEAN"""
      -- Both bounds of the result for the materializations are in the image of the upper bounds of the arguments by
      -- the upper bound of the function, which is the upper bound of the result.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «fun_apply_sound:requires/7», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the function and the arguments are gradual types with arrows of the node's group,
      -- whose function checks are exact.
      obtain ⟨B, law⟩ := Nest.group_apply_sound_law canonical_node rn d (fn := «fun») (args := args) (g := g) (ss := ss) (by assumption) (by assumption)
        (by assumption) (by assumption) «static?»
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «fun_apply_sound:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at requires
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hf, ha⟩, hs⟩, hg⟩, hss⟩, -⟩, mg⟩, mss⟩, ok₁⟩, ok₂⟩ := requires
      obtain ⟨r₁, run₁⟩ : ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» args «static?» =
          .ok (.tuple #[.atom "ok", r]) := by
        cases h : Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» args «static?» with
        | error err => rw [h] at ok₁; cases ok₁
        | ok v =>
          rw [h, Lynx.Except.ok_bind] at ok₁
          split at ok₁
          · exact ⟨_, rfl⟩
          · simp at ok₁
      obtain ⟨r₂, run₂⟩ : ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D depth) g ss «static?» =
          .ok (.tuple #[.atom "ok", r]) := by
        cases h : Elixir.Module.Types.Descr.«fun_apply/3» (D depth) g ss «static?» with
        | error err => rw [h] at ok₂; cases ok₂
        | ok v =>
          rw [h, Lynx.Except.ok_bind] at ok₂
          split at ok₂
          · exact ⟨_, rfl⟩
          · simp at ok₂
      obtain ⟨u₁, ub₁, sub⟩ := law depth hB (by simpa using hf) ha (Nest.boolean_mode hs) (by simpa using hg) hss
        mg mss r₁ r₂ run₁ run₂
      simp only [Lynx.apply_eq, «fun_apply_sound:ensures/7»]
      simp [run₁, run₂, Erlang.erlang.«element/2», ub₁, sub, Lynx.Term.true]
      """
    )

    law(fun_apply_upper(fun, args, others, static?, depth, node),
      requires:
        arrows_gradual?(fun, {depth + 1, node}) and gradual_arguments?(args, {depth, node}) and
          gradual_arguments?(others, {depth, node}) and is_boolean(static?) and (depth?(depth) and recursive_node?(node)) and
          uppers_in?(args, others) and match?({:ok, _}, Descr.fun_apply(fun, args, static?)) and
          match?({:ok, _}, Descr.fun_apply(fun, others, static?)),
      ensures:
        Descr.subtype?(
          Descr.upper_bound(elem(Descr.fun_apply(fun, args, static?), 1)),
          Descr.upper_bound(elem(Descr.fun_apply(fun, others, static?), 1))
        ),
      proof: ~LEAN"""
      -- The upper bound of the result is the image of the upper bounds of the arguments by the upper bound of the
      -- function, which grows with them.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «fun_apply_upper:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the function and the arguments are gradual types with arrows of the node's group,
      -- whose function checks are exact.
      obtain ⟨B, law⟩ := Nest.group_apply_upper_law canonical_node rn d (fn := «fun») (args := args) (others := others) (by assumption) (by assumption)
        (by assumption) «static?»
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «fun_apply_upper:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at requires
      obtain ⟨⟨⟨⟨⟨⟨⟨hf, ha⟩, ho⟩, hs⟩, -⟩, hu⟩, ok₁⟩, ok₂⟩ := requires
      obtain ⟨r₁, run₁⟩ : ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» args «static?» =
          .ok (.tuple #[.atom "ok", r]) := by
        cases h : Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» args «static?» with
        | error err => rw [h] at ok₁; cases ok₁
        | ok v =>
          rw [h, Lynx.Except.ok_bind] at ok₁
          split at ok₁
          · exact ⟨_, rfl⟩
          · simp at ok₁
      obtain ⟨r₂, run₂⟩ : ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» others «static?» =
          .ok (.tuple #[.atom "ok", r]) := by
        cases h : Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» others «static?» with
        | error err => rw [h] at ok₂; cases ok₂
        | ok v =>
          rw [h, Lynx.Except.ok_bind] at ok₂
          split at ok₂
          · exact ⟨_, rfl⟩
          · simp at ok₂
      obtain ⟨u₁, u₂, ub₁, ub₂, sub⟩ := law depth hB (by simpa using hf) ha ho (Nest.boolean_mode hs) hu r₁ r₂
        run₁ run₂
      simp only [Lynx.apply_eq, «fun_apply_upper:ensures/6»]
      simp [run₁, run₂, Erlang.erlang.«element/2», ub₁, ub₂, sub, Lynx.Term.true]
      """
    )

    law(fun_apply_precise(fun, args, fun2, args2, depth, node),
      requires:
        arrows_gradual?(fun, {depth + 1, node}) and gradual_arguments?(args, {depth, node}) and
          arrows_gradual?(fun2, {depth + 1, node}) and gradual_arguments?(args2, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          precise?(fun, fun2) and all_precise?(args, args2) and
          match?({:ok, _}, Descr.fun_apply(fun, args, false)),
      ensures:
        case Descr.fun_apply(fun2, args2, false) do
          {:ok, result2} -> precise?(elem(Descr.fun_apply(fun, args, false), 1), result2)
          _ -> false
        end,
      proof: ~LEAN"""
      -- Less precise functions and arguments succeed too, and the bounds of their results are the images of their
      -- bounds, which grow with them.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «fun_apply_precise:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the function and the arguments are gradual types with arrows of the node's group,
      -- whose function checks are exact.
      obtain ⟨B, law⟩ := Nest.group_apply_precise_law canonical_node rn d (fn := «fun») (args := args) (fn₂ := fun2) (args₂ := args2) (by assumption) (by assumption)
        (by assumption) (by assumption)
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «fun_apply_precise:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at requires
      obtain ⟨⟨⟨⟨⟨⟨⟨hf, ha⟩, hf₂⟩, ha₂⟩, -⟩, pf⟩, pa⟩, ok₁⟩ := requires
      obtain ⟨r₁, run₁⟩ : ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» args (.atom "false") =
          .ok (.tuple #[.atom "ok", r]) := by
        cases h : Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» args (.atom "false") with
        | error err => rw [h] at ok₁; cases ok₁
        | ok v =>
          rw [h, Lynx.Except.ok_bind] at ok₁
          split at ok₁
          · exact ⟨_, rfl⟩
          · simp at ok₁
      obtain ⟨r₂, e₂, prec⟩ := law depth hB (by simpa using hf) ha (by simpa using hf₂) ha₂ pf pa r₁ run₁
      simp only [Lynx.apply_eq, «fun_apply_precise:ensures/6»]
      simp [run₁, e₂, Erlang.erlang.«element/2», prec, Lynx.Term.true]
      """
    )

    law(fun_apply_modes(fun, args, depth, node),
      requires:
        arrows_gradual?(fun, {depth + 1, node}) and gradual_arguments?(args, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          (match?({:ok, _}, Descr.fun_apply(fun, args, true)) or
             match?({:ok, _}, Descr.fun_apply(fun, args, false))),
      ensures:
        case {Descr.fun_apply(fun, args, true), Descr.fun_apply(fun, args, false)} do
          {{:ok, strict}, {:ok, gradual}} ->
            Descr.equal?(Descr.upper_bound(strict), Descr.upper_bound(gradual))

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- Both modes succeed on the same condition, with the same upper bound.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «fun_apply_modes:requires/4», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.2
      -- Any recursive node: the function and the arguments are gradual types with arrows of the node's group,
      -- whose function checks are exact.
      obtain ⟨B, law⟩ := Nest.group_apply_modes_law canonical_node rn d (fn := «fun») (args := args) (by assumption) (by assumption)
      refine ⟨max bound B, fun depth deep => ?_⟩
      obtain ⟨hb, hB⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «fun_apply_modes:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at requires
      obtain ⟨⟨⟨hf, ha⟩, -⟩, hok⟩ := requires
      rcases law depth hB (by simpa using hf) ha with ⟨r₁, r₂, u₁, u₂, e₁, e₂, ub₁, ub₂, eq⟩ | ⟨F₁, F₂⟩
      · simp only [Lynx.apply_eq, «fun_apply_modes:ensures/4»]
        simp [e₁, e₂, ub₁, ub₂, eq, Lynx.Term.true]
      · exfalso
        generalize Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» args (.atom "true") = x₁ at F₁ hok
        generalize Elixir.Module.Types.Descr.«fun_apply/3» (D depth) «fun» args (.atom "false") = x₂ at F₂ hok
        cases x₁ with
        | error err => simp at hok
        | ok v₁ =>
          simp only [Lynx.Except.ok_bind] at hok
          split at hok
          · exact F₁ _ rfl
          · simp only [pure, Except.pure, Lynx.Except.ok_bind] at hok
            cases x₂ with
            | error err => simp at hok
            | ok v₂ =>
              simp only [Lynx.Except.ok_bind] at hok
              split at hok
              · exact F₂ _ rfl
              · simp at hok
      """
    )

    law(union_precise(left, right, left2, right2, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          arrows_gradual?(left2, {depth, node}) and
          arrows_gradual?(right2, {depth, node}) and (depth?(depth) and recursive_node?(node)) and precise?(left, left2) and
          precise?(right, right2),
      ensures: precise?(Descr.bare_union(left, right), Descr.bare_union(left2, right2)),
      proof: ~LEAN"""
      -- The bounds of the results are the bounds' unions, which keep the order of precision.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «union_precise:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right, left2, right2]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «union_precise:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, ha₂⟩, hb₂⟩, -⟩, pa⟩, pb⟩ := requires
      have ga := gg left (by simp) canonical_left depth (by omega) ha
      have gb := gg right (by simp) canonical_right depth (by omega) hb
      have ga₂ := gg left2 (by simp) canonical_left2 depth (by omega) ha₂
      have gb₂ := gg right2 (by simp) canonical_right2 depth (by omega) hb₂
      obtain ⟨c, c₂, r, r₂, p⟩ := Nest.gg_union_prec pk hK ga gb ga₂ gb₂ (by simpa using pa) (by simpa using pb)
      simp only [Lynx.apply_eq, «union_precise:ensures/6»]
      simp [r, r₂, p, Lynx.Term.true]
      """
    )

    law(intersection_precise(left, right, left2, right2, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          arrows_gradual?(left2, {depth, node}) and
          arrows_gradual?(right2, {depth, node}) and (depth?(depth) and recursive_node?(node)) and precise?(left, left2) and
          precise?(right, right2),
      ensures:
        precise?(Descr.bare_intersection(left, right), Descr.bare_intersection(left2, right2)),
      proof: ~LEAN"""
      -- The bounds of the results are the bounds' intersections, which keep the order of precision.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «intersection_precise:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right, left2, right2]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «intersection_precise:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, ha₂⟩, hb₂⟩, -⟩, pa⟩, pb⟩ := requires
      have ga := gg left (by simp) canonical_left depth (by omega) ha
      have gb := gg right (by simp) canonical_right depth (by omega) hb
      have ga₂ := gg left2 (by simp) canonical_left2 depth (by omega) ha₂
      have gb₂ := gg right2 (by simp) canonical_right2 depth (by omega) hb₂
      obtain ⟨c, c₂, r, r₂, p⟩ := Nest.gg_inter_prec pk hK ga gb ga₂ gb₂ (by simpa using pa) (by simpa using pb)
      simp only [Lynx.apply_eq, «intersection_precise:ensures/6»]
      simp [r, r₂, p, Lynx.Term.true]
      """
    )

    law(difference_precise(left, right, left2, right2, depth, node),
      requires:
        arrows_gradual?(left, {depth, node}) and arrows_gradual?(right, {depth, node}) and
          arrows_gradual?(left2, {depth, node}) and
          arrows_gradual?(right2, {depth, node}) and (depth?(depth) and recursive_node?(node)) and precise?(left, left2) and
          precise?(right, right2),
      ensures: precise?(Descr.bare_difference(left, right), Descr.bare_difference(left2, right2)),
      proof: ~LEAN"""
      -- The bounds of the results are the bounds' differences, which keep the order of precision.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «difference_precise:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [left, right, left2, right2]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «difference_precise:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, ha₂⟩, hb₂⟩, -⟩, pa⟩, pb⟩ := requires
      have ga := gg left (by simp) canonical_left depth (by omega) ha
      have gb := gg right (by simp) canonical_right depth (by omega) hb
      have ga₂ := gg left2 (by simp) canonical_left2 depth (by omega) ha₂
      have gb₂ := gg right2 (by simp) canonical_right2 depth (by omega) hb₂
      obtain ⟨c, c₂, r, r₂, p⟩ := Nest.gg_diff_prec pk hK ga gb ga₂ gb₂ (by simpa using pa) (by simpa using pb)
      simp only [Lynx.apply_eq, «difference_precise:ensures/6»]
      simp [r, r₂, p, Lynx.Term.true]
      """
    )

    law(negation_precise(descr, descr2, depth, node),
      requires:
        arrows_gradual?(descr, {depth, node}) and arrows_gradual?(descr2, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and precise?(descr, descr2),
      ensures: precise?(Descr.bare_negation(descr), Descr.bare_negation(descr2)),
      proof: ~LEAN"""
      -- The bounds of the results are the bounds' negations, which keep the order of precision.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «negation_precise:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.2
      -- Any recursive node: the inputs are gradual types of the node's group, where the plain operations act
      -- on both bounds and the checks are exact.
      obtain ⟨Nd, L, N, K, pk, gg⟩ := Nest.group_inputs canonical_node rn d [descr, descr2]
      refine ⟨max bound (K + 4), fun depth deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have requires := requires depth hb
      simp only [Lynx.apply_eq, «negation_precise:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨⟨ha, ha₂⟩, -⟩, pa⟩ := requires
      have ga := gg descr (by simp) canonical_descr depth (by omega) ha
      have ga₂ := gg descr2 (by simp) canonical_descr2 depth (by omega) ha₂
      obtain ⟨c, c₂, r, r₂, p⟩ := Nest.gg_neg_prec pk hK ga ga₂ (by simpa using pa)
      simp only [Lynx.apply_eq, «negation_precise:ensures/4»]
      simp [r, r₂, p, Lynx.Term.true]
      """
    )

    law(tuple_insert_precise(tuple, index, value, tuple2, value2, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and arrows_gradual?(value, {depth, node}) and
          arrows_gradual?(tuple2, {depth + 1, node}) and
          arrows_gradual?(value2, {depth, node}) and (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and
          index >= 0 and
          not Descr.empty?(value) and precise?(tuple, tuple2) and precise?(value, value2) and
          is_map(Descr.tuple_insert_at(tuple, index, value)),
      ensures:
        case Descr.tuple_insert_at(tuple2, index, value2) do
          result when is_map(result) ->
            precise?(Descr.tuple_insert_at(tuple, index, value), result)

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- Inserting less precise values into less precise tuples inserts into their bounds, which keep the order.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_insert_precise:requires/7», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      simp only [hp, Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.1.2
      -- Any recursive node: the insertion gives a map exactly when the lower bound holds only tuples long enough
      -- and the upper bound one, which less precise tuples keep, and its bounds are the insertions into the bounds.
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hi⟩, hi0⟩, -⟩, -⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_insert_precise canonical_node rn d canonical_tuple canonical_value canonical_tuple2
        canonical_value2 i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_insert_precise:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hv⟩, hg₂⟩, hv₂⟩, -⟩, -⟩, -⟩, -⟩, pr⟩, prv⟩, hmap⟩ := r
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«tuple_insert_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map R) := by
        cases h : Elixir.Module.Types.Descr.«tuple_insert_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨R₂, run₂, pr₂⟩ := law depth' hK (by simpa using hg) (by simpa using hv) (by simpa using hg₂)
        (by simpa using hv₂) (by simpa using pr) (by simpa using prv) R run
      simp only [Lynx.apply_eq, «tuple_insert_precise:ensures/7»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl,
        run₂, Lynx.Except.ok_bind]
      simp [run, pr₂, Lynx.Term.true]
      """
    )

    law(tuple_replace_precise(tuple, index, value, tuple2, value2, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and arrows_gradual?(value, {depth, node}) and
          arrows_gradual?(tuple2, {depth + 1, node}) and
          arrows_gradual?(value2, {depth, node}) and (depth?(depth) and recursive_node?(node)) and
          is_integer(index) and
          index >= 0 and
          not Descr.empty?(value) and precise?(tuple, tuple2) and precise?(value, value2) and
          is_map(Descr.tuple_replace_at(tuple, index, value)),
      ensures:
        case Descr.tuple_replace_at(tuple2, index, value2) do
          result when is_map(result) ->
            precise?(Descr.tuple_replace_at(tuple, index, value), result)

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- Replacing deletes and inserts, both of which keep the order of precision.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_replace_precise:requires/7», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      simp only [hp, Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.1.2
      -- Any recursive node: the deletions keep the order of precision and give one map from a bound on, named
      -- before a deep invariant covering the insertions into them, which keep the order too.
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hi⟩, hi0⟩, -⟩, -⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_replace_precise canonical_node rn d canonical_tuple canonical_value canonical_tuple2
        canonical_value2 i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_replace_precise:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hv⟩, hg₂⟩, hv₂⟩, -⟩, -⟩, -⟩, -⟩, pr⟩, prv⟩, hmap⟩ := r
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«tuple_replace_at/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value = .ok (.map R) := by
        cases h : Elixir.Module.Types.Descr.«tuple_replace_at/3»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) value with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨R₂, run₂, pr₂⟩ := law depth' hK (by simpa using hg) (by simpa using hv) (by simpa using hg₂)
        (by simpa using hv₂) (by simpa using pr) (by simpa using prv) R run
      simp only [Lynx.apply_eq, «tuple_replace_precise:ensures/7»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl,
        run₂, Lynx.Except.ok_bind]
      simp [run, pr₂, Lynx.Term.true]
      """
    )

    law(tuple_delete_precise(tuple, index, tuple2, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and arrows_gradual?(tuple2, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and precise?(tuple, tuple2) and is_map(Descr.tuple_delete_at(tuple, index)),
      ensures:
        case Descr.tuple_delete_at(tuple2, index) do
          result when is_map(result) -> precise?(Descr.tuple_delete_at(tuple, index), result)
          _ -> false
        end,
      proof: ~LEAN"""
      -- Deleting from less precise tuples deletes from their bounds, which keep the order of precision.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_delete_precise:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      simp only [hp, Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: the deletion gives a map exactly when the lower bound holds only tuples longer than the
      -- index and the upper bound one, which less precise tuples keep, and its bounds are the deletions from the bounds.
      obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hi⟩, hi0⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_delete_precise canonical_node rn (d + 1) canonical_tuple canonical_tuple2 i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_delete_precise:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨hg, hg₂⟩, -⟩, -⟩, -⟩, pr⟩, hmap⟩ := r
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«tuple_delete_at/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) = .ok (.map R) := by
        cases h : Elixir.Module.Types.Descr.«tuple_delete_at/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) with
        | error _ => rw [h] at hmap; cases hmap
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hmap
          cases r <;> simp [Erlang.erlang.«is_map/1»] at hmap
          exact ⟨_, rfl⟩
      obtain ⟨R₂, run₂, pr₂⟩ := law depth' hK (by simpa using hg) (by simpa using hg₂) (by simpa using pr) R run
      simp only [Lynx.apply_eq, «tuple_delete_precise:ensures/5»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl,
        run₂, Lynx.Except.ok_bind]
      simp [run, pr₂, Lynx.Term.true]
      """
    )

    law(tuple_values_precise(tuple, tuple2, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and arrows_gradual?(tuple2, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and precise?(tuple, tuple2) and
          Descr.tuple_values(tuple) != :badtuple,
      ensures:
        case Descr.tuple_values(tuple2) do
          :badtuple -> false
          values -> precise?(Descr.tuple_values(tuple), values)
        end,
      proof: ~LEAN"""
      -- The values of the bounds of less precise tuples are less precise.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_values_precise:requires/4», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      simp only [hp, Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: `tuple_values/1` is well defined exactly on gradual types whose lower bound holds only
      -- tuples and whose upper bound holds some, which less precise types keep, and the bounds of the values are the
      -- values of the bounds.
      obtain ⟨K, law⟩ := Nest.g_values_precise canonical_node rn (d + 1) canonical_tuple canonical_tuple2
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_values_precise:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨hg, hg₂⟩, -⟩, pr⟩, hv⟩ := r
      obtain ⟨r₀, run₀, nb₀⟩ : ∃ r, Elixir.Module.Types.Descr.«tuple_values/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple = .ok r ∧ r ≠ .atom "badtuple" := by
        cases h : Elixir.Module.Types.Descr.«tuple_values/1»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple with
        | error _ => rw [h] at hv; cases hv
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hv
          refine ⟨r, rfl, fun e => ?_⟩
          subst e; simp [Erlang.erlang.«/=/2»] at hv
      obtain ⟨r, r₂, run, run₂, nb₂, pr₂⟩ := law depth' hK (by simpa using hg) (by simpa using hg₂) (by simpa using pr)
        ⟨r₀, run₀, nb₀⟩
      simp only [Lynx.apply_eq, «tuple_values_precise:ensures/4»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl,
        run₂, Lynx.Except.ok_bind]
      split
      · exact absurd rfl nb₂
      · simp [run, pr₂, Lynx.Term.true]
      """
    )

    law(tuple_fetch_precise(tuple, index, tuple2, depth, node),
      requires:
        arrows_gradual?(tuple, {depth + 1, node}) and arrows_gradual?(tuple2, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and is_integer(index) and
          index >= 0 and precise?(tuple, tuple2) and kept_dynamic?(tuple, tuple2) and
          match?({_, _}, Descr.tuple_fetch(tuple, index)),
      ensures:
        case Descr.tuple_fetch(tuple2, index) do
          {optional2, element2} ->
            (not elem(Descr.tuple_fetch(tuple, index), 0) or optional2) and
              precise?(elem(Descr.tuple_fetch(tuple, index), 1), element2)

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- The tuples nest at most `d + 1` levels.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «tuple_fetch_precise:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      simp only [hp, Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: less precise types keep the tuples the fetch needs, and the bounds of the fetched
      -- elements are the fetches from the bounds.
      obtain ⟨⟨⟨⟨⟨-, hi⟩, hi0⟩, -⟩, -⟩, -⟩ := checked
      obtain ⟨z, rfl⟩ : ∃ z : Int, index = .integer z := by
        cases index <;> simp [Erlang.erlang.«is_integer/1»] at hi
        exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by simp [Erlang.erlang.«>=/2», Int.isGE_compare] at hi0; omega⟩
      obtain ⟨K, law⟩ := Nest.g_fetch_precise canonical_node rn (d + 1) canonical_tuple canonical_tuple2 i
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «tuple_fetch_precise:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨hg, hg₂⟩, -⟩, -⟩, -⟩, pr⟩, kd⟩, hf⟩ := r
      obtain ⟨fl, ty, run⟩ : ∃ fl ty, Elixir.Module.Types.Descr.«tuple_fetch/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) = .ok (.tuple #[fl, ty]) := by
        cases h : Elixir.Module.Types.Descr.«tuple_fetch/2»
            (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') tuple (.integer i) with
        | error _ => rw [h] at hf; cases hf
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hf
          split at hf
          · rename_i a b; exact ⟨a, b, rfl⟩
          · simp at hf
      -- A less precise type keeps the dynamic part.
      have kd' : ∀ X, tuple = .map X → Lynx.Term.mapLookup X (.atom "dynamic") ≠ none →
          ∃ X₂, tuple2 = .map X₂ ∧ Lynx.Term.mapLookup X₂ (.atom "dynamic") ≠ none := by
        intro X e hD
        subst e
        obtain ⟨Dy, hD⟩ := Option.ne_none_iff_exists'.mp hD
        cases tuple2 with
        | map X₂ =>
          refine ⟨X₂, rfl, fun h => ?_⟩
          simp [«kept_dynamic?/2», Lynx.Term.getMapKeys_single, hD, Erlang.erlang.«is_map/1»,
            Erlang.erlang.«is_map_key/2», any_key, h, Lynx.Except.andAlso] at kd
        | _ =>
          simp [«kept_dynamic?/2», Lynx.Term.getMapKeys_single, hD, Erlang.erlang.«is_map/1»,
            Lynx.Except.andAlso] at kd
      obtain ⟨fl', ty', fl₂, ty₂, run', run₂, bA, bB, opt, pr₂⟩ := law depth' hK (by simpa using hg)
        (by simpa using hg₂) (by simpa using pr) kd' ⟨fl, ty, run⟩
      simp only [Lynx.apply_eq, «tuple_fetch_precise:ensures/5»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
      rcases bA with rfl | rfl <;> rcases bB with rfl | rfl
      all_goals simp [run', run₂, pr₂, Erlang.erlang.«element/2», Lynx.Except.andAlso, Lynx.Term.true] at opt ⊢
      """
    )

    law(map_get_precise(map, key, map2, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          arrows_gradual?(map2, {depth + 1, node}) and (depth?(depth) and recursive_node?(node)) and
          precise?(map, map2) and kept_dynamic?(map, map2) and
          match?({:ok, _}, Descr.map_get(map, key)),
      ensures:
        case Descr.map_get(map2, key) do
          {:ok, value2} -> precise?(elem(Descr.map_get(map, key), 1), value2)
          _ -> false
        end,
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the key `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_get_precise:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the key type's split is the same at every call depth, and less precise maps hold fewer
      -- static maps and more dynamic ones.
      obtain ⟨K, law⟩ := Nest.g_get_preciseKG canonical_node rn d canonical_map canonical_key canonical_map2
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_get_precise:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨hg, hk⟩, hg₂⟩, -⟩, pr⟩, -⟩, hget⟩ := r
      obtain ⟨T, run⟩ : ∃ T, Elixir.Module.Types.Descr.«map_get/2»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key = .ok (.tuple #[.atom "ok", T]) := by
        cases h : Elixir.Module.Types.Descr.«map_get/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key with
        | error _ => rw [h] at hget; cases hget
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hget
          split at hget
          · rename_i a; exact ⟨a, rfl⟩
          · simp at hget
      obtain ⟨T₂, run₂, prT⟩ := law depth' hK (by simpa using hg) (by simpa using hk) (by simpa using hg₂)
        (by simpa using pr) T run
      simp only [Lynx.apply_eq, «map_get_precise:ensures/5»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
        at run
      simp [run, run₂, prT, Erlang.erlang.«element/2», Lynx.Term.true]
      """
    )

    law(map_put_precise(map, key, value, map2, value2, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          arrows_gradual?(value, {depth, node}) and
          arrows_gradual?(map2, {depth + 1, node}) and arrows_gradual?(value2, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          precise?(map, map2) and kept_dynamic?(map, map2) and precise?(value, value2) and
          kept_dynamic?(value, value2) and match?({:ok, _}, Descr.map_put(map, key, value)),
      ensures:
        case Descr.map_put(map2, key, value2) do
          {:ok, descr2} -> precise?(elem(Descr.map_put(map, key, value), 1), descr2)
          _ -> false
        end,
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the key and values `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_precise:requires/7», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.2
      -- Any recursive node: both puts run as jobs of one invariant, the lower parts included one way and the upper
      -- parts the other way, so the bounds of the results are.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have req : ∀ m, bound ≤ m →
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map
            (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") ∧
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) key (.tuple #[.integer (d : Int), node]) =
            .ok (.atom "true") ∧
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) value (.tuple #[.integer (d : Int), node]) =
            .ok (.atom "true") ∧
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map2
            (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") ∧
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) value2 (.tuple #[.integer (d : Int), node]) =
            .ok (.atom "true") ∧
          «precise?/2» (Elixir.STTDescrProofsTest.D m) map map2 = .ok (.atom "true") ∧
          «precise?/2» (Elixir.STTDescrProofsTest.D m) value value2 = .ok (.atom "true") := by
        intro m hm
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_put_precise:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hk⟩, hgv⟩, hg₂⟩, hgv₂⟩, -⟩, pr⟩, -⟩, prv⟩, -⟩, -⟩ := r
        exact ⟨by simpa using hg, by simpa using hk, by simpa using hgv, by simpa using hg₂, by simpa using hgv₂,
          pr, prv⟩
      -- A less precise value keeps the dynamic part.
      have kd' : ∀ Z, value = .map Z → Lynx.Term.mapLookup Z (.atom "dynamic") ≠ none →
          ∃ Z₂, value2 = .map Z₂ ∧ Lynx.Term.mapLookup Z₂ (.atom "dynamic") ≠ none := by
        intro Z e hD
        have kd := checked.1.2
        subst e
        obtain ⟨Dy, hD⟩ := Option.ne_none_iff_exists'.mp hD
        cases value2 with
        | map Z₂ =>
          refine ⟨Z₂, rfl, fun h => ?_⟩
          simp [«kept_dynamic?/2», Lynx.Term.getMapKeys_single, hD, Erlang.erlang.«is_map/1»,
            Erlang.erlang.«is_map_key/2», any_key, h, Lynx.Except.andAlso] at kd
        | _ =>
          simp [«kept_dynamic?/2», Lynx.Term.getMapKeys_single, hD, Erlang.erlang.«is_map/1»,
            Lynx.Except.andAlso] at kd
      obtain ⟨K, law⟩ := Nest.g_put_precisePA canonical_node rn d canonical_map canonical_key canonical_value
        canonical_map2 canonical_value2 ⟨bound, fun m hm => (req m hm).1⟩ ⟨bound, fun m hm => (req m hm).2.1⟩
        ⟨bound, fun m hm => (req m hm).2.2.1⟩ ⟨bound, fun m hm => (req m hm).2.2.2.1⟩
        ⟨bound, fun m hm => (req m hm).2.2.2.2.1⟩ ⟨bound, fun m hm => (req m hm).2.2.2.2.2.1⟩
        ⟨bound, fun m hm => (req m hm).2.2.2.2.2.2⟩ kd'
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_precise:requires/7», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      have hput := r.2
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«map_put/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key value = .ok (.tuple #[.atom "ok", R]) := by
        cases h : Elixir.Module.Types.Descr.«map_put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key value with
        | error _ => rw [h] at hput; cases hput
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hput
          split at hput
          · rename_i x; exact ⟨x, rfl⟩
          · simp at hput
      obtain ⟨R₂, run₂, prR⟩ := law depth' hm R run
      simp only [Lynx.apply_eq, «map_put_precise:ensures/7»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
        at run
      simp [run, run₂, prR, Erlang.erlang.«element/2», Lynx.Term.true]
      """
    )

    law(map_update_precise(map, key, value, mode, map2, value2, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          arrows_gradual?(value, {depth, node}) and
          arrows_gradual?(map2, {depth + 1, node}) and arrows_gradual?(value2, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and not Descr.empty?(value) and precise?(map, map2) and
          kept_dynamic?(map, map2) and precise?(value, value2) and kept_dynamic?(value, value2) and
          match?({_, _, _}, Descr.map_update(map, key, value, mode, true)),
      ensures:
        case Descr.map_update(map2, key, value2, mode, true) do
          {old2, descr2, _} ->
            precise?(elem(Descr.map_update(map, key, value, mode, true), 0), old2) and
              precise?(elem(Descr.map_update(map, key, value, mode, true), 1), descr2)

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the key and values `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_precise:requires/8», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.1.1.1.2
      -- Any recursive node: keeping and rejecting run on the parts of the less precise map type at the key's split,
      -- whose exact maps and old values give the bounds of the results; forcing gives the maps of the put, and the
      -- puts on less precise map types give the maps of their updates. Gradual values update the map types made
      -- dynamic with their dynamic parts.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have req : ∀ m, bound ≤ m →
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map
            (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") ∧
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) key (.tuple #[.integer (d : Int), node]) =
            .ok (.atom "true") ∧
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) value (.tuple #[.integer (d : Int), node]) =
            .ok (.atom "true") ∧
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map2
            (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") ∧
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) value2 (.tuple #[.integer (d : Int), node]) =
            .ok (.atom "true") ∧
          «precise?/2» (Elixir.STTDescrProofsTest.D m) map map2 = .ok (.atom "true") ∧
          «precise?/2» (Elixir.STTDescrProofsTest.D m) value value2 = .ok (.atom "true") := by
        intro m hm
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_update_precise:requires/8», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hk⟩, hgv⟩, hg₂⟩, hgv₂⟩, -⟩, -⟩, -⟩, pr⟩, -⟩, prv⟩, -⟩, -⟩ := r
        exact ⟨by simpa using hg, by simpa using hk, by simpa using hgv, by simpa using hg₂, by simpa using hgv₂,
          pr, prv⟩
      -- Less precise types keep the dynamic part.
      have kdm : ∀ X, map = .map X → Lynx.Term.mapLookup X (.atom "dynamic") ≠ none →
          ∃ X₂, map2 = .map X₂ ∧ Lynx.Term.mapLookup X₂ (.atom "dynamic") ≠ none := by
        intro X e hD
        have kd := checked.1.1.1.2
        subst e
        obtain ⟨Dy, hD⟩ := Option.ne_none_iff_exists'.mp hD
        cases map2 with
        | map X₂ =>
          refine ⟨X₂, rfl, fun h => ?_⟩
          simp [«kept_dynamic?/2», Lynx.Term.getMapKeys_single, hD, Erlang.erlang.«is_map/1»,
            Erlang.erlang.«is_map_key/2», any_key, h, Lynx.Except.andAlso] at kd
        | _ =>
          simp [«kept_dynamic?/2», Lynx.Term.getMapKeys_single, hD, Erlang.erlang.«is_map/1»,
            Lynx.Except.andAlso] at kd
      have kdv : ∀ Z, value = .map Z → Lynx.Term.mapLookup Z (.atom "dynamic") ≠ none →
          ∃ Z₂, value2 = .map Z₂ ∧ Lynx.Term.mapLookup Z₂ (.atom "dynamic") ≠ none := by
        intro Z e hD
        have kd := checked.1.2
        subst e
        obtain ⟨Dy, hD⟩ := Option.ne_none_iff_exists'.mp hD
        cases value2 with
        | map Z₂ =>
          refine ⟨Z₂, rfl, fun h => ?_⟩
          simp [«kept_dynamic?/2», Lynx.Term.getMapKeys_single, hD, Erlang.erlang.«is_map/1»,
            Erlang.erlang.«is_map_key/2», any_key, h, Lynx.Except.andAlso] at kd
        | _ =>
          simp [«kept_dynamic?/2», Lynx.Term.getMapKeys_single, hD, Erlang.erlang.«is_map/1»,
            Lynx.Except.andAlso] at kd
      obtain ⟨K, law⟩ := Nest.g_update_precisePU canonical_node rn d canonical_map canonical_key canonical_value
        canonical_map2 canonical_value2 ⟨bound, fun m hm => (req m hm).1⟩ ⟨bound, fun m hm => (req m hm).2.1⟩
        ⟨bound, fun m hm => (req m hm).2.2.1⟩ ⟨bound, fun m hm => (req m hm).2.2.2.1⟩
        ⟨bound, fun m hm => (req m hm).2.2.2.2.1⟩ ⟨bound, fun m hm => (req m hm).2.2.2.2.2.1⟩
        ⟨bound, fun m hm => (req m hm).2.2.2.2.2.2⟩ kdm kdv
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_update_precise:requires/8», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨⟨⟨-, hmode⟩, hne⟩, -⟩, -⟩, -⟩, -⟩, hupd⟩ := r
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨md, hmd, rfl⟩ : ∃ md, Nest.Mode md ∧ mode = .atom md := by
        rcases mt with rfl | rfl | rfl
        · exact ⟨"force", Or.inl rfl, rfl⟩
        · exact ⟨"keep", Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨"reject", Or.inr (Or.inr rfl), rfl⟩
      have hne' : Elixir.Module.Types.Descr.«empty?/1» (Elixir.STTDescrProofsTest.D depth') value =
          .ok (.atom "false") := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Elixir.STTDescrProofsTest.D depth') value with
        | error e => rw [h] at hne; simp at hne
        | ok b =>
          rw [h] at hne
          simp only [Lynx.Except.ok_bind] at hne
          unfold Erlang.erlang.«not/1» at hne
          split at hne <;> simp_all
      obtain ⟨T, R, er, run⟩ : ∃ T R er, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key value (.atom md)
            (.atom "true") = .ok (.tuple #[T, R, er]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key value (.atom md) (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      obtain ⟨T₂, R₂, er₂, run₂, prT, prR⟩ := law depth' hm md hmd hne' run
      simp only [Lynx.apply_eq, «map_update_precise:ensures/8»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
        at run
      simp [run, run₂, prT, prR, Erlang.erlang.«element/2», Lynx.Except.andAlso, Lynx.Term.true]
      """
    )

    law(map_to_list_precise(map, map2, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(map2, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and
          precise?(map, map2) and kept_dynamic?(map, map2) and
          match?({:ok, _}, Descr.map_to_list(map)),
      ensures:
        case Descr.map_to_list(map2) do
          {:ok, list2} -> precise?(elem(Descr.map_to_list(map), 1), list2)
          _ -> false
        end,
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels and their lists `d + 2`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_to_list_precise:requires/4», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the lists of both parts are exact on their maps, so monotone in them, and the bounds of
      -- the result are the lists of the static maps and those with the lists of the dynamic maps.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨K, law⟩ := Nest.g_tolist_preciseTP canonical_node rn (d + 1) canonical_map canonical_map2
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_to_list_precise:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨⟨hg, hg₂⟩, -⟩, pr⟩, -⟩, hl⟩ := r
      obtain ⟨L, run⟩ : ∃ L, Elixir.Module.Types.Descr.«map_to_list/1»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map = .ok (.tuple #[.atom "ok", L]) := by
        cases h : Elixir.Module.Types.Descr.«map_to_list/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map with
        | error _ => rw [h] at hl; cases hl
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hl
          split at hl
          · rename_i a; exact ⟨a, rfl⟩
          · simp at hl
      obtain ⟨L₂, run₂, prL⟩ := law depth' hK (by simpa using hg) (by simpa using hg₂) (by simpa using pr) L run
      simp only [Lynx.apply_eq, «map_to_list_precise:ensures/4»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
        at run
      simp [run, run₂, prL, Erlang.erlang.«element/2», Lynx.Term.true]
      """
    )

    # Keys carry no gradual guarantee: a key type is the range of keys, its static part those that must exist, and
    # it does not make the map or the value gradual. Getting at a gradual key gets at its range, its upper bound,
    # while changing at it changes less than at its upper bound, as the keys of its static part surely exist.
    law(map_get_upper_key(map, key, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          (depth?(depth) and recursive_node?(node)),
      ensures:
        case {Descr.map_get(map, key), Descr.map_get(map, Descr.upper_bound(key))} do
          {{:ok, value}, {:ok, value2}} -> Descr.equal?(value, value2)
          {result, result2} -> result == result2
        end,
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the key `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_get_upper_key:requires/4», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.2
      -- Any recursive node: the key type and its upper bound split into the same keys at every call depth.
      obtain ⟨K, law⟩ := Nest.g_get_upper_keyKG canonical_node rn d canonical_map canonical_key
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hK⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_get_upper_key:requires/4», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨hg, hk⟩, -⟩ := r
      obtain ⟨u, r₁, r₂, ru, run₁, run₂, h⟩ := law depth' hK (by simpa using hg) (by simpa using hk)
      simp only [Lynx.apply_eq, «map_get_upper_key:ensures/4»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
      simp only [ru, run₁, run₂, Lynx.Except.ok_bind]
      rcases h with ⟨T₁, T₂, rfl, rfl, eq⟩ | ⟨rfl, rfl | rfl⟩
      · simp [eq, Lynx.Term.true]
      all_goals simp [Lynx.Term.true, Erlang.erlang.«==/2»]
      """
    )

    law(map_put_upper_key(map, key, value, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          arrows_gradual?(value, {depth, node}) and (depth?(depth) and recursive_node?(node)) and
          match?({:ok, _}, Descr.map_put(map, key, value)),
      ensures:
        case Descr.map_put(map, Descr.upper_bound(key), value) do
          {:ok, descr2} -> Descr.subtype?(elem(Descr.map_put(map, key, value), 1), descr2)
          _ -> false
        end,
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the key and value `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_put_upper_key:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.2
      -- Any recursive node: the key and its upper bound split into static splits, the first selecting the keys of
      -- the second, and a second deep invariant covers the updates at both, where both parts of the put at the key
      -- hold in the parts of the put at its upper bound.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      obtain ⟨K, law⟩ := Nest.g_put_upper_keyGK canonical_node rn d canonical_map canonical_key canonical_value
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_upper_key:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.1⟩
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_upper_key:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.1.2⟩
        ⟨bound, fun m hm => by
          have r := requires m hm
          simp only [Lynx.apply_eq, «map_put_upper_key:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
            Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
          simpa using r.1.1.2⟩
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_put_upper_key:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨-, hput⟩ := r
      obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«map_put/3»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key value = .ok (.tuple #[.atom "ok", R]) := by
        cases h : Elixir.Module.Types.Descr.«map_put/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key value with
        | error _ => rw [h] at hput; cases hput
        | ok r =>
          rw [h, Lynx.Except.ok_bind] at hput
          split at hput
          · rename_i a; exact ⟨a, rfl⟩
          · simp at hput
      obtain ⟨ub, R₂, run₂, sub⟩ := law depth' hm R run
      simp only [Lynx.apply_eq, «map_put_upper_key:ensures/5»]
      simp [run, ub, run₂, sub, Erlang.erlang.«element/2», Lynx.Term.true]
      """
    )

    law(map_update_upper_key(map, key, value, mode, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          arrows_gradual?(value, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          not Descr.empty?(value) and
          match?({_, _, _}, Descr.map_update(map, key, value, mode, true)),
      ensures:
        case Descr.map_update(map, Descr.upper_bound(key), value, mode, true) do
          {old2, descr2, _} ->
            Descr.subtype?(elem(Descr.map_update(map, key, value, mode, true), 0), old2) and
              Descr.subtype?(elem(Descr.map_update(map, key, value, mode, true), 1), descr2)

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the key and values `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_update_upper_key:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.2
      -- Any recursive node: the old values carry to the upper bound's split, which holds the same keys, and the maps
      -- of keeping or rejecting are those of the static splits it selects, while forcing reads the puts of a second
      -- deep invariant; a gradual value updates the map type made dynamic with its dynamic part.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have reqs : ∀ m, bound ≤ m → _ := fun m hm => by
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_update_upper_key:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        exact r
      have hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map
          (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") :=
        ⟨bound, fun m hm => by simpa using (reqs m hm).1.1.1.1.1.1⟩
      have hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) key
          (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") :=
        ⟨bound, fun m hm => by simpa using (reqs m hm).1.1.1.1.1.2⟩
      have hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) value
          (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") :=
        ⟨bound, fun m hm => by simpa using (reqs m hm).1.1.1.1.2⟩
      have ubK := Nest.ub_lawUK canonical_node rn canonical_key hGk
      obtain ⟨K, law⟩ := Nest.g_update_upper_keyUP canonical_node rn d canonical_map canonical_key canonical_value
        hG hGk hGv
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      obtain ⟨⟨⟨-, hmode⟩, hne⟩, hupd⟩ := reqs depth' hb
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨md, hmd, rfl⟩ : ∃ md, Nest.Mode md ∧ mode = .atom md := by
        rcases mt with rfl | rfl | rfl
        · exact ⟨"force", Or.inl rfl, rfl⟩
        · exact ⟨"keep", Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨"reject", Or.inr (Or.inr rfl), rfl⟩
      have hne' : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
          value = .ok (.atom "false") := by
        cases h : Elixir.Module.Types.Descr.«empty?/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            value with
        | error e => rw [h] at hne; simp at hne
        | ok b =>
          rw [h] at hne
          simp only [Lynx.Except.ok_bind] at hne
          unfold Erlang.erlang.«not/1» at hne
          split at hne <;> simp_all
      obtain ⟨T, R, er, run⟩ : ∃ T R er, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key value (.atom md)
            (.atom "true") = .ok (.tuple #[T, R, er]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key value (.atom md) (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      obtain ⟨T₂, R₂, er₂, run₂, sT, sR⟩ := law depth' hm md hmd hne' run
      simp only [Lynx.apply_eq, «map_update_upper_key:ensures/6»]
      simp [run, ubK, run₂, sT, sR, Erlang.erlang.«element/2», Lynx.Except.andAlso, Lynx.Term.true]
      """
    )

    law(map_delete_upper_key(map, key, mode, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and
          match?({_, _, _}, Descr.map_update(map, key, :delete, mode, true)),
      ensures:
        case Descr.map_update(map, Descr.upper_bound(key), :delete, mode, true) do
          {old2, descr2, _} ->
            Descr.subtype?(elem(Descr.map_update(map, key, :delete, mode, true), 0), old2) and
              Descr.subtype?(elem(Descr.map_update(map, key, :delete, mode, true), 1), descr2)

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the key `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_delete_upper_key:requires/5», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.2
      -- Any recursive node: the old values and found flags at the key's split carry to its upper bound's, which
      -- holds the same keys, and the maps of the static splits it selects; the updates of both parts of a gradual
      -- map unite into gradual types whose bounds hold those at the key's split.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map
          (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := ⟨bound, fun m hm => by
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_delete_upper_key:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        simpa using r.1.1.1.1⟩
      have hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) key
          (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") := ⟨bound, fun m hm => by
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_delete_upper_key:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        simpa using r.1.1.1.2⟩
      have ubK := Nest.ub_lawUK canonical_node rn canonical_key hGk
      obtain ⟨K, law⟩ := Nest.g_delete_upper_keyUO canonical_node rn d canonical_map canonical_key hG hGk
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_delete_upper_key:requires/5», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨-, hmode⟩, hupd⟩ := r
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨md, hmd, rfl⟩ : ∃ md, Nest.Mode md ∧ mode = .atom md := by
        rcases mt with rfl | rfl | rfl
        · exact ⟨"force", Or.inl rfl, rfl⟩
        · exact ⟨"keep", Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨"reject", Or.inr (Or.inr rfl), rfl⟩
      obtain ⟨T, R, er, run⟩ : ∃ T R er, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key (.atom "delete") (.atom md)
            (.atom "true") = .ok (.tuple #[T, R, er]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key (.atom "delete") (.atom md) (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      obtain ⟨T₂, R₂, er₂, run₂, sT, sR⟩ := law depth' hm md hmd run
      simp only [Lynx.apply_eq, «map_delete_upper_key:ensures/5»]
      simp [run, ubK, run₂, sT, sR, Erlang.erlang.«element/2», Lynx.Except.andAlso, Lynx.Term.true]
      """
    )

    law(map_delete_precise(map, key, mode, map2, depth, node),
      requires:
        arrows_gradual?(map, {depth + 1, node}) and arrows_gradual?(key, {depth, node}) and
          arrows_gradual?(map2, {depth + 1, node}) and
          (depth?(depth) and recursive_node?(node)) and
          mode in [:force, :keep, :reject] and precise?(map, map2) and kept_dynamic?(map, map2) and
          match?({_, _, _}, Descr.map_update(map, key, :delete, mode, true)),
      ensures:
        case Descr.map_update(map2, key, :delete, mode, true) do
          {old2, descr2, _} ->
            precise?(elem(Descr.map_update(map, key, :delete, mode, true), 0), old2) and
              precise?(elem(Descr.map_update(map, key, :delete, mode, true), 1), descr2)

          _ ->
            false
        end,
      proof: ~LEAN"""
      -- The maps nest at most `d + 1` levels, and the key `d`.
      obtain ⟨bound, requires⟩ := requires
      have checked := requires bound (Nat.le_refl _)
      simp only [Lynx.apply_eq, «map_delete_precise:requires/6», Lynx.Term.true] at checked
      obtain ⟨p, hp⟩ : ∃ p, Erlang.erlang.«+/2» depth (.integer 1) = .ok p := by
        cases h : Erlang.erlang.«+/2» depth (.integer 1) with
        | error err => rw [h] at checked; cases checked
        | ok p => exact ⟨p, rfl⟩
      rw [hp, Lynx.Except.ok_bind] at checked
      simp only [Lynx.Except.andAlso_eq_true, Lynx.Except.orElse_eq_true] at checked
      obtain ⟨d, rfl, rn⟩ := Nest.depth_rec checked.1.1.1.1.2
      -- Any recursive node: deleting runs on the parts of the less precise map type at the key's split, and the
      -- exact maps and old values of the parts give the bounds of the results.
      simp only [Erlang.erlang.«+/2_integers», Except.ok.injEq] at hp
      subst hp
      have req : ∀ m, bound ≤ m →
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map
            (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") ∧
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) key (.tuple #[.integer (d : Int), node]) =
            .ok (.atom "true") ∧
          «arrows_gradual?/2» (Elixir.STTDescrProofsTest.D m) map2
            (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") ∧
          «precise?/2» (Elixir.STTDescrProofsTest.D m) map map2 = .ok (.atom "true") := by
        intro m hm
        have r := requires m hm
        simp only [Lynx.apply_eq, «map_delete_precise:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
          Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
        obtain ⟨⟨⟨⟨⟨⟨⟨hg, hk⟩, hg₂⟩, -⟩, -⟩, pr⟩, -⟩, -⟩ := r
        exact ⟨by simpa using hg, by simpa using hk, by simpa using hg₂, pr⟩
      -- A less precise map type keeps the dynamic part.
      have kd' : ∀ X, map = .map X → Lynx.Term.mapLookup X (.atom "dynamic") ≠ none →
          ∃ X₂, map2 = .map X₂ ∧ Lynx.Term.mapLookup X₂ (.atom "dynamic") ≠ none := by
        intro X e hD
        have kd := checked.1.2
        subst e
        obtain ⟨Dy, hD⟩ := Option.ne_none_iff_exists'.mp hD
        cases map2 with
        | map X₂ =>
          refine ⟨X₂, rfl, fun h => ?_⟩
          simp [«kept_dynamic?/2», Lynx.Term.getMapKeys_single, hD, Erlang.erlang.«is_map/1»,
            Erlang.erlang.«is_map_key/2», any_key, h, Lynx.Except.andAlso] at kd
        | _ =>
          simp [«kept_dynamic?/2», Lynx.Term.getMapKeys_single, hD, Erlang.erlang.«is_map/1»,
            Lynx.Except.andAlso] at kd
      obtain ⟨K, law⟩ := Nest.g_delete_precisePR canonical_node rn d canonical_map canonical_key canonical_map2
        ⟨bound, fun m hm => (req m hm).1⟩ ⟨bound, fun m hm => (req m hm).2.1⟩ ⟨bound, fun m hm => (req m hm).2.2.1⟩
        ⟨bound, fun m hm => (req m hm).2.2.2⟩ kd'
      refine ⟨max bound K, fun depth' deep => ?_⟩
      obtain ⟨hb, hm⟩ := Nat.max_le.mp deep
      have r := requires depth' hb
      simp only [Lynx.apply_eq, «map_delete_precise:requires/6», Lynx.Term.true, Lynx.Except.andAlso_eq_true,
        Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind] at r
      obtain ⟨⟨⟨⟨-, hmode⟩, -⟩, -⟩, hupd⟩ := r
      have mt : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject" := by
        by_cases h : mode = .atom "force"
        · exact Or.inl h
        by_cases h' : mode = .atom "keep"
        · exact Or.inr (Or.inl h')
        by_cases h'' : mode = .atom "reject"
        · exact Or.inr (Or.inr h'')
        simp [Lynx.Term.isMember, h, h', h''] at hmode
      obtain ⟨md, hmd, rfl⟩ : ∃ md, Nest.Mode md ∧ mode = .atom md := by
        rcases mt with rfl | rfl | rfl
        · exact ⟨"force", Or.inl rfl, rfl⟩
        · exact ⟨"keep", Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨"reject", Or.inr (Or.inr rfl), rfl⟩
      obtain ⟨T, R, er, run⟩ : ∃ T R er, Elixir.Module.Types.Descr.«map_update/5»
          (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth') map key (.atom "delete") (.atom md)
            (.atom "true") = .ok (.tuple #[T, R, er]) := by
        cases h : Elixir.Module.Types.Descr.«map_update/5» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth')
            map key (.atom "delete") (.atom md) (.atom "true") with
        | error e => rw [h] at hupd; simp at hupd
        | ok r =>
          rw [h] at hupd
          simp only [Lynx.Except.ok_bind] at hupd
          split at hupd
          · rename_i a b c; exact ⟨a, b, c, rfl⟩
          · simp at hupd
      obtain ⟨T₂, R₂, er₂, run₂, prT, prR⟩ := law depth' hm md hmd run
      simp only [Lynx.apply_eq, «map_delete_precise:ensures/6»]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
      rw [show Lynx.Dispatcher.ofTable Erlang.program.fun_table depth' = Elixir.STTDescrProofsTest.D depth' from rfl]
        at run
      simp [run, run₂, prT, prR, Erlang.erlang.«element/2», Lynx.Except.andAlso, Lynx.Term.true]
      """
    )
  end
end
