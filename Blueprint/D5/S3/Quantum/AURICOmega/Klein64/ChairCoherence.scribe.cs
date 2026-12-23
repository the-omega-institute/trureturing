using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64;

internal sealed class ChairCoherenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Klein64/ChairCoherence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The adjoint criterion for a common local matrix on the central and outer chairs.",
        H("The Same Local Matrix on Every Chair"),
        Blocks(
            Paragraph(Text("Let S be any coefficient type, z a distinguished element of S, "
                + "and B a table on pairs of natural numbers with values in S. "
                + "For natural endpoints g and p define the block b(g,p) to be zero if g is zero "
                + "and the bitwise exclusive or of g and p otherwise. The local label l(g,p) is p "
                + "if g is zero and g otherwise. The selector pick(t,x,y) gives x if t holds and y otherwise.")),
            Node("entry", "Coefficient from one slot to another", Entry(),
                "Repeat B inside each block and use z between distinct blocks.",
                DescribeRole.Definition),
            Paragraph(Text("For each natural n let P be the ordered pairs of distinct endpoints "
                + "from zero through n. Write I for the positive labels through n. "
                + "Block numbers may exceed n and only their equality is used. "
                + "For a slot x write r(x) for its reversal. Write K(x,y) for entry with "
                + "parameters z and B and the endpoints of x followed by those of y. "
                + "Take any function f from S to S. For complex coefficients take z to be zero "
                + "and f to be complex conjugation. At n equal to seven each block then acts on "
                + "seven of the fifty-six off-diagonal slots of the three-bit cube.")),
            Node("adjoint_iff_scalar", "A scalar fixed by conjugation", Criterion(),
                "Reversing two distinct central slots places them in different outer blocks, "
                + "so each off-diagonal coefficient equals z. Reversing both copies of a central slot "
                + "in the coefficient with equal indices forces its diagonal coefficient to be fixed by f. "
                + "The slot with two distinct positive endpoints compares their diagonal values. "
                + "If I is empty take c equal to z. Conversely the block and local labels together "
                + "recover the slot by exclusive or cancellation. Thus the scalar rule uses c for "
                + "equal slots and z otherwise, and reversal preserves equality of slots.",
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Node(string name, string title, Formula formula,
        string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("chair-coherence-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula EqTo(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula All(Formula x, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, x, Sp, Colon, Sp, type, Close, Comma, Sp, body);
    private static Formula Par(Formula x) => Seq(Open, x, Close);

    private static Formula Entry()
    {
        Formula g = F.Id("g"), p = F.Id("p"), u = F.Id("u"), v = F.Id("v"), z = F.Id("z");
        Formula same = EqTo(Call("b", g, p), Call("b", u, v));
        Formula value = Call("B", Call("l", g, p), Call("l", u, v));
        return All(Seq(g, Comma, p, Comma, u, Comma, v), Seq(Mathbb, Grp(F.Id("N"))),
            EqTo(Call("entry", z, F.Id("B"), g, p, u, v), Call("pick", same, value, z)));
    }

    private static Formula Criterion()
    {
        Formula x = F.Id("x"), y = F.Id("y"), z = F.Id("z"), c = F.Id("c");
        Formula i = F.Id("i"), j = F.Id("j");
        Formula adjoint = All(Seq(x, Comma, y), F.Id("P"), EqTo(Call("K", x, y),
            Call("f", Call("K", Call("r", x), Call("r", y)))));
        Formula scalar = All(Seq(i, Comma, j), F.Id("I"),
            EqTo(Call("B", i, j), Call("pick", EqTo(i, j), c, z)));
        Formula witness = Seq(Exists, Sp, Open, c, Sp, Colon, Sp, F.Id("S"), Close, Comma, Sp,
            new Formula.Logic(EqTo(Call("f", c), c), FormulaLogicOperator.And, Par(scalar)));
        return new Formula.Logic(EqTo(Call("f", z), z), FormulaLogicOperator.Implies,
            Par(new Formula.Logic(Par(adjoint), FormulaLogicOperator.Iff, Par(witness))));
    }
}
