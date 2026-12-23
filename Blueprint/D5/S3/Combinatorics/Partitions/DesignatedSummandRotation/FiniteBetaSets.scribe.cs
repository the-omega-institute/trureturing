using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.DesignatedSummandRotation;

internal sealed class FiniteBetaSetsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Fourier/yaqubi2026designatedsummands");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Finite beta sets, two-runner decomposition, signed charge and runner capacity.",
            "external-open-problem-resolution"),
        H("Finite beta sets and two runners"),
        Blocks(
            Paragraph(Text("Yaqubi and Mirzavaziri mark one actual row in each block of equal positive row lengths "
                + "and use ordered tuples of prescribed total size (§2, Definition 2.1). Their Problem 6.5 asks for "
                + "a statistic whose residues modulo 3 give three equally large classes on tuples of total size 3n + 2 "
                + "when k is at least 4 and k ≡ 1 modulo 3, preferably with an explicit Young diagram bijection. "
                + "See arXiv:2611.05623v2, §6, p. 20. <https://arxiv.org/pdf/2611.05623v2#page=20>")),
            Paragraph(Text("Lemma 3.1 of Hao (arXiv:2103.02135v1, pp. 7–8) gives a size-preserving bijection "
                + "from marked partitions to quintuples of three even-part partitions, a staircase and a partition "
                + "into distinct multiples of three. Its ordinary-partition step uses the 2-core and 2-quotient in (3.1). The finite beta-set "
                + "construction below uses fixed padding and orders the runners by even positions first. "
                + "<https://arxiv.org/pdf/2103.02135v1#page=7>")),

            Theorem("rank_le", "Lower bound by rank",
                "For any natural t, any strictly increasing e from Fin t to the naturals and any i in Fin t, "
                + "val(i) is the zero-based natural rank of i.",
                Le(Call("val", Id("i")), Call("e", Id("i")))),
            Definition("BetaSet", "Finite beta sets of prescribed cardinality",
                "For each natural t, BetaSet t is the subtype of finite sets of naturals with cardinality t.",
                Equal(Call("BetaSet", Id("t")), Subtype(Id("B"), Call("Finset", Naturals()),
                    Equal(Call("card", Id("B")), Id("t"))))),
            Definition("PaddedRows", "Padded row lengths",
                "For each natural t, PaddedRows t is the subtype of antitone maps from Fin t to the naturals. "
                + "Rows are indexed from the top and may end in zeros.",
                Equal(Call("PaddedRows", Id("t")), Subtype(Id("r"),
                    new Formula.TypeArrow(Call("Fin", Id("t")), Naturals()), Call("Antitone", Id("r"))))),
            Definition("rowsBetaEquiv", "Encoding and decoding padded rows",
                "For each natural t, this equivalence takes PaddedRows t to BetaSet t. At each zero-based rank i "
                + "in Fin t, add i to the row length at index t − 1 − i and take the finite set of the results. "
                + "To decode, enumerate the set increasingly, subtract each zero-based rank in the naturals, "
                + "and reverse the resulting sequence."),
            Definition("RowsAtMost", "Diagrams with bounded row count",
                "For each natural t, RowsAtMost t is the subtype of Young diagrams whose column at index zero "
                + "has length at most t, so the number of nonempty rows is at most t.",
                Equal(Call("RowsAtMost", Id("t")), Subtype(F.Mu, Id("YoungDiagram"),
                    Le(Call("colLen", F.Mu, Num(0)), Id("t"))))),
            Definition("betaEquiv", "Encoding and decoding Young diagrams",
                "For each natural t, this equivalence from RowsAtMost t to BetaSet t takes the first t row lengths "
                + "with zero padding and applies rowsBetaEquiv. The inverse decodes the padded lengths and forms "
                + "the diagram with those rows."),
            Theorem("beta_sum", "Sum of encoded positions",
                "For any natural t and diagram μ in RowsAtMost t, let B be the finite set underlying betaEquiv t μ. "
                + "The diagram size counts cells, and range(t) contains the naturals less than t.",
                Equal(ElementSum("b", Id("B")), Add(Size(F.Mu), RangeSum(Id("t"))))),

            Definition("splitRunners", "Even and odd runners",
                "For any finite set B of naturals, this returns an ordered pair of finite sets of naturals. "
                + "Filter B to even positions for the first runner and to odd positions for the second. "
                + "Each runner is the image of its filtered set under natural division by two."),
            Definition("mergeRunners", "Restoring the positions",
                "Given any two finite sets of naturals in even-then-odd order, take the disjoint union of the "
                + "images of the first under q ↦ 2q and of the second under q ↦ 2q + 1."),
            Definition("runnerEquiv", "The split and merge equivalence",
                "This equivalence takes all finite sets of naturals to ordered pairs of finite sets of naturals. "
                + "Its forward map is splitRunners and its inverse is mergeRunners on the two components in order."),
            Theorem("merge_card", "Cardinality after merging",
                "For any finite sets E and O of natural positions, M is mergeRunners E O and card counts members.",
                Equal(Call("card", Id("M")), Add(Call("card", Id("E")), Call("card", Id("O"))))),
            Theorem("merge_sum", "Sum after merging",
                "For any finite sets E and O of natural positions, M is mergeRunners E O. "
                + "Each odd position adds one after doubling.",
                Equal(ElementSum("x", Id("M")),
                    Add(Multiply(Num(2), Add(ElementSum("q", Id("E")), ElementSum("q", Id("O")))),
                        Call("card", Id("O"))))),

            Theorem("packed_sum", "Sum of packed positions",
                "For any naturals a and b, P is the merge of range(a) on the even runner and range(b) on the odd runner.",
                Equal(ElementSum("x", Id("P")),
                    Add(Multiply(Num(2), Add(RangeSum(Id("a")), RangeSum(Id("b")))), Id("b")))),
            Theorem("packed_sum_sub_range_sum", "Packed sum with even padding",
                "Let a, b, t and h be naturals with t = 2h and a + b = t. Sum the positions in the merge of "
                + "range(a) and range(b), in even-then-odd order, and separately sum range(t). Cast both sums to "
                + "integers before subtracting the second from the first. The difference is 2d² − d, where d is "
                + "a minus h in the integers."),
            Theorem("charge_mod_three", "Residues of the signed correction",
                "For every integer d, rem is the Euclidean remainder in the integers.",
                ChargeResidues()),

            Definition("fixedRunnerEquiv", "Decoding runners at their own lengths",
                "For each natural t, this equivalence takes RowsAtMost t to the dependent sum over a in Fin(t + 1) "
                + "of ordered pairs from RowsAtMost a and RowsAtMost (t − a), using the natural value of a. "
                + "Encode the diagram by betaEquiv, split the beta set by parity and take a to be the even cardinality. "
                + "Decode the two runners as beta sets of lengths a and t − a. The inverse encodes at these lengths, "
                + "merges the two runners and decodes at length t."),
            Theorem("signed_weight", "Diagram size from the decoded runners",
                "For any natural h and μ in RowsAtMost (2h), take the index a and the even and odd diagrams E and O "
                + "from fixedRunnerEquiv (2h) μ. The imbalance d is a minus h in the integers. "
                + "All three sizes count cells and are cast to integers in the identity.",
                Equal(Size(F.Mu), Add(Multiply(Num(2), Add(Size(Id("E")), Size(Id("O")))), Charge(Id("d"))))),

            Theorem("colLen_le_card", "A column is bounded by the diagram size",
                "For every Young diagram μ and natural column index j, colLen is the column length and size counts cells.",
                Le(Call("colLen", F.Mu, Id("j")), Size(F.Mu))),
            Definition("paddedDiagram", "Padding a diagram of bounded size",
                "For any natural N and Young diagram μ with at most N cells, this returns μ as an element "
                + "of RowsAtMost (4N + 2), with its row bound obtained from the size bound."),
            Theorem("runner_capacity", "Both runners contain at least N positions",
                "For any natural N and Young diagram μ with at most N cells, take paddedDiagram at N, "
                + "encode it by betaEquiv at length 4N + 2, and apply splitRunners to the resulting finite set. "
                + "Write E and O for the even and odd runners in that order.",
                new Formula.Logic(Le(Id("N"), Call("card", Id("E"))), FormulaLogicOperator.And,
                    Le(Id("N"), Call("card", Id("O")))))),
        []));

    private static DocumentBlock Definition(string name, string title, string prose, Formula? formula = null) =>
        Node(name, title, prose, DescribeRole.Definition, formula);

    private static DocumentBlock Theorem(string name, string title, string prose, Formula? formula = null) =>
        Node(name, title, prose, DescribeRole.Theorem, formula);

    private static DocumentBlock Node(string name, string title, string prose, DescribeRole role, Formula? formula = null) =>
        Describe.Lean(
            DescribeId.Create("finite-beta-sets-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title),
            formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(F.Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Naturals() => F.Seq(F.Mathbb, F.Grp(F.Id("N")));

    private static Formula Subtype(Formula element, Formula type, Formula predicate) =>
        F.Seq(F.OpenBrace, element, F.Colon, F.Sp, type, F.Sp, F.Mid, F.Sp, predicate, F.CloseBrace);

    private static Formula Size(Formula diagram) => Call("size", diagram);

    private static Formula ElementSum(string name, Formula set)
    {
        var element = Id(name);
        var membership = new Formula.Relation(element, FormulaRelationOperator.MemberOf, set);
        return F.Seq(new Formula.Subscript(F.Sum, membership), F.Thin, element);
    }

    private static Formula RangeSum(Formula bound) => ElementSum("i", Call("range", bound));

    private static Formula Charge(Formula imbalance) =>
        Subtract(Multiply(Num(2), new Formula.Power(imbalance, Num(2))), imbalance);

    private static Formula ChargeResidues()
    {
        var remainder = Call("rem", Charge(Id("d")), Num(3));
        return new Formula.Logic(Equal(remainder, Num(0)), FormulaLogicOperator.Or, Equal(remainder, Num(1)));
    }
}
