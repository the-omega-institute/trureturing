using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class AxiswiseAffineIdempotentsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/AxiswiseAffineIdempotents.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Classify the idempotents of an axiswise affine monoid by their ranges, count them, and find the maximal families that commute.",
        H("Idempotents of Axiswise Affine Monoids"),
        Blocks(
            Entry("axiswise-comp", "comp", "Composition of coefficient pairs",
                "Let K be a ring and let I be a type of axes. An operator is a family P of pairs (a,b) in K x K indexed by I. The composite of (a,b) and (c,d) is (ac, ad+b) on each axis."),
            Entry("axiswise-act", "act", "The action on states",
                "The operator (a,b) sends a state x, a function from I to K, to ax+b on each axis."),
            Theorem("axiswise-act-comp", "act_comp", "Composition acts as composition",
                "Over every ring, acting by the composite of P and Q is acting by Q and then by P.",
                "On each axis both sides equal acx + ad + b."),
            Theorem("axiswise-idempotent-iff", "idempotent_iff", "The coordinate criterion",
                "Over every ring, P is idempotent if and only if on every axis the multiplier a satisfies aa = a and the translation b satisfies ab = 0.",
                "The square of (a,b) is (aa, ab+b). Compare the two coordinates."),
            Theorem("axiswise-keep-or-pin", "keep_or_pin_iff", "When idempotents only keep or pin",
                "Let I be nonempty. The following are equivalent. First, for every operator P, idempotence of P means exactly that each axis is either (1,0) or has multiplier 0. Second, every idempotent scalar of K is 0 or 1.",
                "If the scalars 0 and 1 are the only idempotents, the coordinate criterion leaves a = 1 with b = 0, or a = 0 with b arbitrary. Conversely, for an idempotent scalar e the operator equal to (e,0) on every axis is idempotent, so the first condition forces e to be 1 or 0. Integral domains and local rings satisfy the condition. The integers modulo 6 do not."),
            Theorem("axiswise-rank-count", "card_idempotents_of_rank", "Idempotents that keep r axes",
                "Let I be finite with n elements, and let K be a finite nontrivial ring whose only idempotents are 0 and 1. For every natural number r, the number of idempotent operators whose multiplier is 1 on exactly r axes is the binomial coefficient n choose r times the (n-r)-th power of the cardinality of K.",
                "Record the set of kept axes and the pinned value on each remaining axis. Every r-element set and every choice of values arise from exactly one idempotent. For r greater than n both sides are zero."),
            Theorem("axiswise-total-count", "card_idempotents_eq_iff", "The total count and its converse",
                "Let I be finite and nonempty with n elements, and let K be a finite ring. The number of idempotent operators equals the n-th power of 1 plus the cardinality of K if and only if K is nontrivial and its only idempotents are 0 and 1.",
                "The idempotent operators form an n-fold product, so it suffices to count the idempotent pairs on one axis. For nontrivial K, the pair (1,0) and the pairs (0,b) are 1 + |K| distinct idempotent pairs. The count is therefore standard exactly when there are no others, and an additional idempotent scalar e gives the additional pair (e,0). For the trivial ring there is one pair, not two."),
            Theorem("axiswise-range-fixed", "mem_range_act_iff", "Ranges are fixed-point sets",
                "Over every ring, a state lies in the range of an idempotent operator P if and only if P fixes it.",
                "If x is P applied to y, applying P again gives x."),
            Theorem("axiswise-range-subset", "range_subset_iff", "Inclusion of ranges",
                "Over every ring, let P be any operator and Q an idempotent one. The range of P is contained in the range of Q if and only if Q composed with P is P.",
                "If the range is contained, Q fixes every value of P, so the two operators agree at every state. The values of an operator at the constant states 0 and 1 determine its coefficients, hence the coefficient families agree."),
            Theorem("axiswise-absorb", "absorb_tfae", "Absorption on the right",
                "Over every ring, let P be any operator and Q an idempotent one. The following are equivalent: the composite of P after Q is P; on every axis the multiplier of P times the multiplier of Q is the multiplier of P; whenever Q sends two states to the same state, so does P.",
                "The second condition gives the third because on each axis P sees x only through the product with the multiplier of Q. For the first from the third, a state and its image under Q have the same image under Q, so P takes equal values on them, and an operator determines its coefficients."),
            Theorem("axiswise-left-regular", "left_regular_band", "Idempotents form a left regular band",
                "Over every commutative ring, if P and Q are idempotent then the composite PQ is idempotent and PQP = PQ.",
                "The multiplier of PQ is ac with both factors idempotent, and a annihilates b while c annihilates d. Both equations follow axis by axis."),
            Theorem("axiswise-range-injective", "range_injOn", "The range determines the idempotent",
                "Over every commutative ring and for every type of axes, two idempotent operators with the same range are equal.",
                "Equal ranges give QP = P and PQ = Q. Then P = QP = (PQ)P = PQ = Q by left regularity. Commutativity matters: the matrices with rows (1,0),(0,0) and (1,1),(0,0) are different idempotents with the same range under left multiplication."),
            Theorem("axiswise-range-flats", "range_bijOn_axis_flats", "Idempotents and coordinate flats",
                "Let K be a commutative ring whose only idempotents are 0 and 1. The range map is a bijection from the idempotent operators onto the sets of states of the form: all x with x(i) = c(i) for every i in J, where J is a set of axes and c is a state.",
                "The range of an idempotent consists of its fixed points, which are free on the kept axes and prescribed on the pinned ones. Conversely, pin the axes in J to the values of c and keep the others. Injectivity is the preceding theorem."),
            Theorem("axiswise-commute", "commute_tfae", "Commuting, meeting and intersecting",
                "Let P and Q be idempotent operators over a commutative ring. The following are equivalent: PQ = QP; the ranges of P and Q have a common point; the range of PQ is the intersection of the two ranges.",
                "If P and Q commute, a state fixed by PQ is fixed by both. The intersection is then nonempty because every range is. If both operators fix c, write e and f for the two multipliers. Both products have multiplier ef and translation (1-ef)c, so they agree. Commutativity of K cannot be dropped, since two idempotent matrices both fix zero and need not commute."),
            Entry("axiswise-through", "through", "The idempotent through a point",
                "Fix a state c over a commutative ring. A family e of idempotent scalars indexed by the axes determines the operator with multiplier e and translation (1-e)c."),
            Theorem("axiswise-through-boolean", "through_boolean", "The Boolean algebra through a point",
                "Fix a state c over a commutative ring K. The construction above is a bijection from families of idempotent scalars onto the idempotent operators that fix c. The families carry the axiswise Boolean algebra in which the meet of e and f is ef, the join is e+f-ef and the complement is 1-e. Under the bijection the meet becomes composition, and the complement of an operator with multiplier a has multiplier 1-a and translation ac. One family lies below another if and only if the first range is contained in the second. The range of a meet is the intersection of the ranges. The range of a join is the set of all x+y-c with x in the first range and y in the second.",
                "An operator that fixes c satisfies b = (1-a)c, which recovers it from its multiplier. A state x lies in the range for e exactly when (1-e)(x-c) = 0. If (1-e)(1-f)(x-c) = 0, then x = y+z-c with y = c+e(x-c) and z = c+(1-e)(x-c), and y and z lie in the two ranges. The remaining clauses follow from this membership test, inclusion of ranges and the theorem on commuting idempotents. When 0 and 1 are distinct and are the only idempotent scalars, the families are the subsets of axes. At c = 0 the join is then the sum of coordinate subspaces, which is usually larger than their union."),
            Theorem("axiswise-maximal", "maximal_commuting_bijOn", "Maximal commuting families are points",
                "Let K be a commutative ring. Assume that the only idempotents of K are 0 and 1, or that there are finitely many states. Assigning to a state c the set of all idempotent operators that fix c is a bijection from states onto the maximal sets of pairwise commuting idempotent operators.",
                "Operators that fix a common state commute. If a commuting set contains all idempotents through c, it contains the constant operator with value c, and any idempotent commuting with this constant fixes c. This gives maximality and recovers c. Conversely, a commuting set has a common fixed state. In the first case, commuting operators that pin the same axis pin it to the same value, and these values assemble to a state for any set of axes. In the second case, apply the finitely many operators one after another: each preserves the states fixed by those it commutes with. Some assumption is needed. In the ring of eventually constant binary sequences, with one axis, operators pinning the n-th entry to the parity of n commute but fix no common state."),
            Theorem("axiswise-regular", "existsUnique_idempotent_range_iff", "Ranges of arbitrary operators",
                "Let I be nonempty and let K be a commutative ring. Every operator, idempotent or not, has the same range as exactly one idempotent operator if and only if K is von Neumann regular, meaning that every scalar a admits x with axa = a.",
                "If axa = a, then e = ax is idempotent and the operator (e,(1-e)b) has the same range as (a,b). Uniqueness is the determination of an idempotent by its range. Conversely, an idempotent (e,f) with the same range as (a,0) fixes 0 and a, so f = 0 and ea = a, while e+f is a multiple of a, say ay. Hence aya = a. Every field is von Neumann regular."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
