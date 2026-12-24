using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class PermutationRingBrokenEdgesDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef KaulMudrock =
        LibraryNoteRef.Create("D5/L/SetFamilies/kaulmudrock2021dpcounting");
    private static readonly LibraryNoteRef LiYang =
        LibraryNoteRef.Create("D5/L/SetFamilies/liyang2024canonicallabelings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of labellings of a closed ring with a prescribed set of broken edges, for any map on each edge, "
        + "and the same count with the label at one node prescribed, for a permutation on each edge.",
        H("Labellings of a ring with a map on each edge"),
        Blocks(
            Theorem("ring-broken-edges", "card_labellings_broken_exactly",
                "Counting labellings by their broken edges", TotalStatement(),
                "The nodes of the ring are 0, ..., n-1, and i + 1 is taken modulo n. The edge from i to i + 1 carries a map σ(i) "
                + "from the finite set F to itself. A labelling f breaks this edge when f(i + 1) differs from σ(i)(f(i)). For n = 1 "
                + "the single edge is a loop. The composite goes once around the ring in the direction of the edges. It applies σ(0) first and "
                + "σ(n - 1) last. In Lean it is written as a left fold over the edges. The maps need not be bijective, B is any set of edges, and "
                + "F may be empty, in which case both sides are 0. The identity is an equality of integers.",
                "Write q for the size of F, k for the size of B and m for the number of fixed points of the composite. "
                + "Follow an open chain and sum over its last label with a weight that depends on the first and the last label. "
                + "An unbroken edge moves the weight along σ(i). A broken edge replaces it by its total over the last label minus the moved weight. "
                + "If no composite of the maps on the edges changes the total weight, then by induction on the "
                + "length the sum over all labellings of the chain is a combination of two quantities, the weight summed along the "
                + "composite map and the total weight. Their coefficients are s and (t - s)/q, where every broken edge contributes a "
                + "factor -1 to s and q - 1 to t. The Lean identity is multiplied by q, so no division occurs. "
                + "The last edge of the ring closes the chain and is taken as the weight. Its sum over the first label is q - 1 if the edge is broken and 1 "
                + "if it is unbroken, whatever the last label is. So no map changes the total weight, and the formula follows.",
                "The hypothesis that n is at least 1 provides the node 0 and the successor i + 1. With no node there is one empty labelling, while "
                + "the formula would give q.",
                "Two special cases follow by substitution. They are not separate Lean declarations. For k = 0 the count is m, so the labellings "
                + "without a broken edge are as many as the fixed points of the composite. If every "
                + "map is the identity or one involution without fixed points, the composite is the identity when the number of "
                + "edges with the involution is even, and then m = q. When that number is odd the composite is the involution, and m = 0.",
                "When all edges are broken and every map is a permutation, the labellings are the colorings of a full cover of the cycle in the sense "
                + "of correspondence coloring. For cycles of length at least 3, Li and Yang give this count for every full cover, in the proof of their "
                + "Theorem 3.9. Kaul and Mudrock determine the least number of colorings over all covers. For q at least 2 this is the value at m = 0 "
                + "for an even cycle and at m = q for an odd cycle. With identity maps the formula gives the chromatic polynomial of the cycle."),
            Theorem("permutation-ring-broken-edges-initial", "card_labellings_broken_exactly_of_initial",
                "The count with a prescribed first label", InitialStatement(),
                "Here every edge carries a permutation. The other conventions are those of the previous theorem. "
                + "The last factor is card(F) - 1 if the composite fixes a, and -1 otherwise.",
                "The chain identity is applied with a weight that is zero unless the first label is a. A permutation of the last label "
                + "does not change the total of this weight. Exactly q - 1 labels at the last node break the last edge, and exactly one does not, because "
                + "that edge carries a permutation.",
                "Within permutations this is finer than the total count. It gives the number of labellings from each label a, which depends on whether the "
                + "composite fixes a, and the total retains only the number of fixed labels. It does not contain the previous theorem, "
                + "which allows arbitrary maps.",
                "The permutation hypothesis cannot be dropped. Take F = {0, 1}, n = 2, σ(0) the identity, σ(1) the constant map 0, B = {0} and a = 0. "
                + "The first edge is broken only by the label 1 at node 1, and the second edge is then unbroken, so there is exactly one such labelling and the left side is 2. "
                + "The composite fixes 0, so the right side is 1 - 1 = 0. This example is checked by hand and is not a Lean declaration."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, Formula formula, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Coloring/PermutationRingBrokenEdges." + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(LiYang, KaulMudrock),
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula X(string name) => F.Id(name);
    private static Formula Word(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Word(name), [.. args]);
    private static Formula App(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Card(Formula value) => Call("card", value);
    private static Formula SetOf(string name, Formula type, Formula body) =>
        Card(Seq(OpenBrace, Sp, X(name), Sp, Colon, Sp, type, Sp, Mid, Sp, body, Sp, CloseBrace));

    private static Formula N => X("n");
    private static Formula FinN => Call("Fin", N);
    private static Formula At(Formula index) => new Formula.Subscript(F.SigmaLower, index);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Composite =>
        Par(Seq(At(Seq(N, Minus, D(1))), Sp, Circ, Sp, Dot, Dot, Dot, Sp, Circ, Sp, At(D(0))));
    private static Formula LeadingTerm => Pow(Par(Seq(Card(X("F")), Minus, D(1))), Card(X("B")));
    private static Formula Sign => Pow(Par(Seq(Minus, D(1))), Card(X("B")));
    private static Formula ExactlyBroken => All("i", FinN, new Formula.Logic(
        Par(new Formula.Relation(App(X("f"), Seq(X("i"), Plus, D(1))), FormulaRelationOperator.NotEqual,
            App(At(X("i")), App(X("f"), X("i"))))),
        FormulaLogicOperator.Iff, Par(Seq(X("i"), Sp, InMacro, Sp, X("B")))));

    private static Formula Setting(Formula maps, Formula body) => All("F", Word("FiniteType"),
        Seq(Forall, Sp, N, Sp, InMacro, Sp, Seq(Mathbb, Grp(X("N"))), Comma, Sp,
            new Formula.Logic(Par(new Formula.Relation(D(1), FormulaRelationOperator.LessThanOrEqual, N)),
                FormulaLogicOperator.Implies,
                Par(Seq(Forall, Sp, F.SigmaLower, Sp, Colon, Sp, new Formula.TypeArrow(FinN, maps),
                    Comma, Sp, All("B", Call("Finset", FinN), body))))));

    private static Formula InitialStatement() => Setting(Call("Perm", X("F")), All("a", X("F"), Equal(
        Seq(Card(X("F")), Sp, Cdot, Sp, SetOf("f", new Formula.TypeArrow(FinN, X("F")),
            new Formula.Logic(Par(Equal(App(X("f"), D(0)), X("a"))), FormulaLogicOperator.And, Par(ExactlyBroken)))),
        Seq(LeadingTerm, Plus, Sign, Sp, Seq(Left, OpenBrace, new Formula.Aligned([
            Seq(Card(X("F")), Minus, D(1), Sp, Amp, Sp, Equal(App(Composite, X("a")), X("a"))),
            Seq(Minus, D(1), Sp, Amp, Sp, new Formula.Relation(App(Composite, X("a")),
                FormulaRelationOperator.NotEqual, X("a")))]), Right, Dot)))));

    private static Formula TotalStatement() => Setting(Par(new Formula.TypeArrow(X("F"), X("F"))), Equal(
        SetOf("f", new Formula.TypeArrow(FinN, X("F")), ExactlyBroken),
        Seq(LeadingTerm, Plus, Sign, Sp, Par(Seq(
            SetOf("x", X("F"), Equal(App(Composite, X("x")), X("x"))), Minus, D(1))))));
}
