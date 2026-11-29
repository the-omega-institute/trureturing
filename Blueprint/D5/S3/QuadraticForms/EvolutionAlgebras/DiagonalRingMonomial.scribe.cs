using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class DiagonalRingMonomialDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/DiagonalRingMonomial";
    private const string Digest =
        "Invertible matrices preserving perfect diagonal products decompose over orthogonal idempotents.";

    private static Formula Apply(Formula function, params Formula[] args) =>
        new Formula.Apply(function, [.. args]);
    private static Formula Op(string name, params Formula[] args) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), args);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Presentation(string declaration)
    {
        var a = F.Id("A");
        var b = F.Id("B");
        var p = F.Id("p");
        var e = F.Id("e");
        var i = F.Id("i");
        var j = F.Id("j");
        var x = F.Id("x");
        var w = F.Id("w");
        var c = F.Id("c");
        var m = F.Id("m");
        var weight = Sub(w, j);
        var power = Seq(Grp(Sub(w, i)), Caret, Grp(m));
        var coefficients = Equal(Multiply(weight, Apply(c, i, j)),
            Multiply(power, Apply(c, Apply(p, i), Apply(p, j))));
        return declaration switch
        {
            "product_preserving_monomial" => new Formula.Logic(
                new Formula.Logic(Op("Preserves", a), FormulaLogicOperator.And, Equal(Multiply(a, b), D(1))),
                FormulaLogicOperator.Implies, Op("PermutationDecomposition", a, b)),
            "projected_structure_coefficients" => coefficients,
            "cornerProjection_val" => Equal(Op("val", Op("proj", e, i, x)), Multiply(Sub(e, i), x)),
            _ => throw new System.ArgumentOutOfRangeException(nameof(declaration))
        };
    }

    private static DocumentBlock DescribeResult(string id, string declaration, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.FromAuthor(Disp(Presentation(declaration))), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))));

    public DocumentDefinition Create() =>
        DocumentDefinition.Create(ScribeNode.Create(Digest, H("Monomial decomposition over a commutative ring"),
            Blocks(
                Paragraph(Text(
                    "Let b be a finite basis of a module over a commutative ring. Assume mixed products vanish "
                    + "and the constant products of b form a second basis. The arity m is at least two. "
                    + "Write A for a matrix acting on column vectors and B for its inverse.")),
                DescribeResult("permutation-decomposition", "product_preserving_monomial",
                    "The inverse matrix determines the permutation partition",
                    "In row i, let a and c be entries from distinct columns. Put both labels into a mixed tuple, "
                    + "and fill its other m−2 slots with any single column label. This yields that column’s "
                    + "(m−2)nd power times ac equal to zero. The entries of a unimodular row "
                    + "generate the unit ideal, so ac = 0. Products of the row idempotents AᵢⱼBⱼᵢ "
                    + "give a complete orthogonal partition indexed by bijective row-to-column assignments. "
                    + "On a permutation piece, the only possible entry in each row is a unit in that corner ring."),
                DescribeResult("corner-coefficients", "projected_structure_coefficients",
                    "Product preservation on each corner",
                    "Here p is the input-to-output permutation on a corner, wᵢ is its unit for input i, "
                    + "and c(i,j) is the j-coordinate of the constant product at input i. "
                    + "Project the constant-tuple identities to the corner ring and compare the coordinates "
                    + "in the underlying natural basis."),
                DescribeResult("corner-projection", "cornerProjection_val",
                    "The corner projection in coordinates",
                    "The projection into the corner of an idempotent acts by multiplication by that idempotent."))));
}
