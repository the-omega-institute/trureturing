using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Fourier;

internal sealed class LiuDimensionSevenDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Fourier/LiuDimensionSeven.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Fourier/liu2026davenportbinary");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum full Fourier support in dimension seven is twenty.",
        H("Liu's dimension-seven extremal support"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sparsity"),
                DeclarationHandle.Create(Owner + "sparsity"),
                H("Fourier support size"),
                StatementSource.FromAuthor(Disp(Sparsity())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The normalized Fourier transform uses the character with exponent "
                    + "given by the binary dot product. The sum and the normalization are in "
                    + "ZMod 3. The support ranges over the entire frequency space."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("unique-zero"),
                DeclarationHandle.Create(Owner + "UniqueZero"),
                H("Unique zero"),
                StatementSource.FromAuthor(Disp(UniqueZero())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The function vanishes exactly at the zero vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("nu-seven"),
                DeclarationHandle.Create(Owner + "nu_seven"),
                H("Exact dimension-seven minimum"),
                StatementSource.FromAuthor(Disp(Minimum())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For a function with a unique zero, Liu's signed-pair argument gives "
                        + "support size congruent to two modulo three and a weighted count of "
                        + "at least 254 pairs. A support size below twenty is at most seventeen, "
                        + "for which the weighted count is at most 208.")),
                    Paragraph(Text(
                        "The attaining spectrum has coefficient minus one on the multiplication "
                        + "graph in three copies of the four-element field and coefficient one on "
                        + "the four-point coset in the other binary slice. The graph contains "
                        + "frequency zero. The two sets are disjoint and have sizes sixteen and four. "
                        + "Fourier inversion identifies these as the coefficients of the witness.")),
                    Paragraph(Text(
                        "Character orthogonality reduces the inverse sum over the multiplication graph "
                        + "to a sum indexed by solutions of a two-by-two linear system. When the third "
                        + "dual coordinate is nonzero, the system has determinant one, so exactly one "
                        + "graph term survives and the coset sum vanishes. When that coordinate is zero, "
                        + "the graph sum equals one if the first two dual coordinates vanish and zero "
                        + "otherwise. The coset contributes the sign of the last bit. The two sums "
                        + "cancel exactly at the zero vector."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Vector() => new Formula.TypeArrow(Call("Fin", D(7)), Call("ZMod", D(2)));
    private static Formula Functions() => new Formula.TypeArrow(
        Seq(Open, Vector(), Close), Call("ZMod", D(3)));
    private static Formula Bind(FormulaQuantifier kind, string name, Formula type, Formula body) =>
        new Formula.BindMany(kind, [new Formula.BoundVariable(FormulaIdentifier.Create(name), type)], body);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);

    private static Formula UniqueZero() => Bind(FormulaQuantifier.ForAll, "f", Functions(),
        new Formula.Logic(Call("UniqueZero", F.Id("f")), FormulaLogicOperator.Iff,
            Bind(FormulaQuantifier.ForAll, "x", Vector(),
                new Formula.Logic(Equal(Call("f", F.Id("x")), D(0)), FormulaLogicOperator.Iff,
                    Equal(F.Id("x"), D(0))))));

    private static Formula Sparsity()
    {
        Formula u = F.Id("u");
        Formula f = F.Id("f");
        Formula coefficient = Seq(Widehat, Grp(f), Open, u, Close);
        Formula nonzero = new Formula.Relation(coefficient, FormulaRelationOperator.NotEqual, D(0));
        Formula support = Seq(OpenBrace, u, InMacro, Seq(Open, Vector(), Close), Mid, nonzero, CloseBrace);
        return Bind(FormulaQuantifier.ForAll, "f", Functions(),
            Equal(Call("sparsity", f), Call("card", support)));
    }

    private static Formula Minimum()
    {
        Formula n = F.Id("n");
        Formula f = F.Id("f");
        Formula admissible = Bind(FormulaQuantifier.Exists, "f", Functions(),
            new Formula.Logic(Call("UniqueZero", f), FormulaLogicOperator.And,
                Equal(Call("sparsity", f), n)));
        Formula sizes = Seq(OpenBrace, n, InMacro, Nat(), Mid, admissible, CloseBrace);
        return Call("IsLeast", sizes, D(2, 0));
    }
}
