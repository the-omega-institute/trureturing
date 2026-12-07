using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.CharacterSums;

internal sealed class DirichletTrianglePerronDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/CharacterSums/DirichletTrianglePerron.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integer endpoints of triangular character sums",
        H("The analytic sum and the primitive-root sieve"),
        Blocks(
            Paragraph(Text("For every natural p and complex Dirichlet character χ modulo p, "
                + "the analytic sum Sχ(x) is the sum of Λ(n)χ(n)(1−n/x) over "
                + "1≤n≤floor(x). The character sieve instead uses the strict range n<p. "
                + "Their equality at x=p retains every Mangoldt prime power, and "
                + "requires neither primitivity nor a nonprincipal character.")),
            Entry("integer-endpoint", "characterTriangle_nat",
                "Agreement with the character sieve at integer endpoints",
                All("p", F.Seq(F.Mathbb, F.Grp(F.Id("N"))),
                    All("chi", Call("DirichletCharacter",
                        F.Seq(F.Mathbb, F.Grp(F.Id("C"))), F.Id("p")),
                        Eq(Call("characterTriangle", F.Id("chi"), F.Id("p")),
                            Call("smoothedCharacterSum", F.Id("p"), F.Id("chi"))))),
                "For every natural p and character χ modulo p, Sχ(p) equals "
                + "smoothedCharacterSum p χ. The latter sums over n<p. The term at "
                + "n=0 vanishes because Λ(0)=0. For p>0, the term at n=p has zero "
                + "triangular weight. For p=0, both original sums are empty."))));

    private static DocumentBlock Entry(string id, string declaration, string title,
        Formula statement, string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Module + declaration), H(title),
            StatementSource.FromAuthor(F.Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll,
            FormulaIdentifier.Create(name), type, body);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
}
