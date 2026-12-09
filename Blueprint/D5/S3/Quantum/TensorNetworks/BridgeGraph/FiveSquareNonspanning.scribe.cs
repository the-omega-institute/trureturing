using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.BridgeGraph;

internal sealed class FiveSquareNonspanningDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/TensorNetworks/BridgeGraph/FiveSquareNonspanning";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first nonspanning square partitions of unequal finite Cartesian carriers.",
        H("Classification of nonspanning square partitions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("nonspanning-iff"),
                DeclarationHandle.Create(Owner + ".nonspanning_iff"),
                H("Exactly five positive blocks in two dimension families"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let X, Y and T be arbitrary finite types. " +
                        "Write a=|X| and b=|Y| and assume 0<a<b. For each natural number n≤5, " +
                        "the statement on the left asks for finite subsets I(t) of X and J(t) of Y, " +
                        "for every t in T. It requires |I(t)|=|J(t)|<a for every t, and every " +
                        "pair (x,y) must belong to exactly one product I(t)×J(t). Exactly n labels " +
                        "have nonempty J(t). The statement on the right requires n=5, at least " +
                        "five available labels in T, and a positive integer d with dimensions " +
                        "(5d,6d) or (6d,7d). Unused labels carry empty subsets.")),
                    Paragraph(Text(
                        "Discard empty blocks. The incident blocks of each row partition the " +
                        "columns, and the incident blocks of each column partition the rows. " +
                        "A column must meet at least two blocks, since its sole block would " +
                        "span the rows. The row and column incidence sums coincide by equality " +
                        "of the two side sizes of each block. As b>a, some row meets at least " +
                        "three blocks. Each column meets one block through that row and at " +
                        "least one outside it. A sole outside block would cover b columns " +
                        "and require b rows. The budget thus forces three blocks through the " +
                        "chosen row and two outside. The two outside column supports cover Y. " +
                        "An overlap would make their row supports disjoint, giving total column " +
                        "size at most a. Hence the outside column supports partition Y.")),
                    Paragraph(Text(
                        "If the outside blocks share a row support S, every inside block has " +
                        "row support X minus S. In any column the unique inside and outside " +
                        "blocks there partition X. The column widths give b=2|S|=3(a−|S|), " +
                        "which yields the family (5d,6d). Otherwise take a row in one outside " +
                        "support and outside the other. Its inside blocks cover exactly the " +
                        "other outside column band. The three inside column supports split " +
                        "between the two outside bands, one support in one band and two in " +
                        "the other. In a band of width w refined by k inside supports, each " +
                        "inside block has side a−w because it and the outside block partition " +
                        "the rows in any of its columns. Thus w=k(a−w). The two widths are " +
                        "a/2 and 2a/3, so a is divisible by six and b=7a/6.")),
                    Paragraph(Text(
                        "For (5d,6d), take consecutive row bands of widths 3d and 2d. " +
                        "Across the first band take two consecutive column intervals of length " +
                        "3d, and across the second take three of length 2d. For (6d,7d), take " +
                        "column bands of widths 3d and 4d. The first splits into two row intervals " +
                        "of length 3d. The second has a square on the first 4d rows and two " +
                        "side-2d squares on the remaining rows. The half-open coordinate intervals " +
                        "cover each pair once. Bijections transport them to any X and Y of these " +
                        "cardinalities. Every square has positive side strictly below a.")),
                    Paragraph(Text(
                        "Equal side sizes supply the block bijections for " +
                        "RectangularBlockPartition.unitary_exact_width. Applied to either " +
                        "construction, that result gives a routed unitary of exact width five " +
                        "on the original exchanged carriers. The present classification " +
                        "concerns the existence of these partitions.")),
                    Paragraph(Text(
                        "Kenyon (arXiv:math/9411215, Theorem 1) studies geometric rectangle " +
                        "tilings by squares. Brooks, Smith, Stone and Tutte (Duke Mathematical " +
                        "Journal 7, 312–340, Section 1) associate geometric square dissections " +
                        "with electrical networks. Otsuki (Hardness of Approximation of Graph " +
                        "Partitioning into Balanced Complete Bipartite Subgraphs, Section 1) " +
                        "defines the corresponding balanced edge-partition problem for general " +
                        "graphs. Here the host is complete bipartite with specified row and " +
                        "column carriers. The classification follows from their incidence sums " +
                        "and unique coverage by arbitrary Cartesian subsets."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) =>
        new Formula.Relation(a, op, b);
    private static Formula Eq(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), op, Seq(Open, b, Close));
    private static Formula And(Formula a, Formula b) => Logic(a, FormulaLogicOperator.And, b);
    private static Formula Mul(byte a, Formula b) => new Formula.Binary(D(a), FormulaBinaryOperator.Multiply, b);
    private static Formula Card(Formula a) => Call("card", a);

    private static Formula Statement()
    {
        Formula X = V("X"), Y = V("Y"), T = V("T"), n = V("n"), d = V("d");
        Formula I = V("I"), J = V("J"), t = V("t");
        Formula a = Card(X), b = Card(Y);
        Formula i = new Formula.Apply(I, [t]), j = new Formula.Apply(J, [t]);
        Formula square = All("t", T, And(Eq(Card(i), Card(j)), Lt(Card(i), a)));
        Formula coverage = All("x", X, All("y", Y,
            Call("ExistsUnique", Seq(t, Colon, T),
                And(Call("mem", V("x"), i), Call("mem", V("y"), j)))));
        Formula partition = Some("I", new Formula.TypeArrow(T, Call("Finset", X)),
            Some("J", new Formula.TypeArrow(T, Call("Finset", Y)),
                And(square, And(coverage, Eq(Card(Call("Active", J)), n)))));
        Formula dimensions = Some("d", V("Nat"), And(Lt(D(0), d),
            Logic(And(Eq(a, Mul(5, d)), Eq(b, Mul(6, d))), FormulaLogicOperator.Or,
                And(Eq(a, Mul(6, d)), Eq(b, Mul(7, d))))));
        Formula criterion = And(Eq(n, D(5)), And(Le(D(5), Card(T)), dimensions));
        Formula hypotheses = And(Lt(D(0), a), And(Lt(a, b), Le(n, D(5))));
        return All("X", V("FiniteType"), All("Y", V("FiniteType"),
            All("T", V("FiniteType"), All("n", V("Nat"),
                Logic(hypotheses, FormulaLogicOperator.Implies,
                    Logic(partition, FormulaLogicOperator.Iff, criterion))))));
    }
}
