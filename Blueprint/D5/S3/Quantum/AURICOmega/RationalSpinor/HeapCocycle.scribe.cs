using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class HeapCocycleDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/HeapCocycle";

    public DocumentDefinition Create()
    {
        Formula p = F.Id("p"), q = F.Id("q"), t = F.Id("t");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The left factors of rational unit quaternions compose with an exact signed cancellation of the middle point.",
            H("Composition of left factors"),
            Blocks(
                Paragraph(Text("A spinor is an integer quaternion with a positive integer radius whose square is its squared norm. It represents the rational unit quaternion obtained by dividing by the radius and need not be in lowest terms. The product multiplies quaternions and radii, and the conjugate keeps the radius. Two spinors are equal here when they represent the same unit quaternion, so a spinor and its antipode are different.")),
                Paragraph(Text("The left factor from p to q is q conj(p). The mathematics belongs to OmegaMath, and the theorem below applies its proof.")),
                Law("rational-spinor-left-cocycle", "left_factor_cocycle", "The middle spinor cancels",
                    All("Spinors", ["p", "q", "t"], Eq(Times(Paren(Times(t, Bar(q))), Paren(Times(q, Bar(p)))), Times(t, Bar(p)))),
                    "The three spinors are arbitrary and may coincide. The later factor stands on the left.",
                    "This is Omega.PythSpinor.left_factor_cocycle. On integer numerators the left side is the squared norm of q times t conj(p), and the radii of the two sides differ by the same factor because the squared norm of q is the square of its radius."))));
    }

    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Bar(Formula body) => Grp(Seq(Overline, Grp(body)));
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
