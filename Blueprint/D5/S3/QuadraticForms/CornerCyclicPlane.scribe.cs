using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class CornerCyclicPlaneDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/CornerCyclicPlane.";

    private static Formula Add(Formula x, Formula y) =>
        new Formula.Binary(x, FormulaBinaryOperator.Add, y);

    public DocumentDefinition Create()
    {
        var x = F.Id("x");
        var y = F.Id("y");

        return DocumentDefinition.Create(ScribeNode.Create(
            "Quadratic refinements of binary alternating forms.",
            H("A symplectic plane for a rotation of order three"),
            Blocks(
                Paragraph(Text("Let V be a vector space over the two-element field, and let B be "
                    + "an alternating bilinear form. Let T be an invertible linear map preserving B. "
                    + "Assume that its cube is the identity and that zero is its only fixed vector. "
                    + "Write q(x) for the pairing of x with its image under T.")),
                Describe.Lean(
                    DescribeId.Create("cyclic-refinement-polarization"),
                    DeclarationHandle.Create(Module + "refinement_add"),
                    H("The rotation recovers the polar form"),
                    StatementSource.FromAuthor(Disp(new Formula.Relation(
                        Call("q", Add(x, y)), FormulaRelationOperator.Equal,
                        Add(Add(Call("q", x), Call("q", y)), Call("B", x, y))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The sum of a vector, its image and its second image is "
                        + "fixed by T, so this sum vanishes. Expanding q on a sum of two vectors "
                        + "and using this relation in the two cross terms yields their pairing."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("cyclic-symplectic-plane"),
                    DeclarationHandle.Create(Module + "split_plane"),
                    H("A stable nondegenerate plane and its orthogonal complement"),
                    StatementSource.FromAuthor(Disp(Call("StableOrthogonalPlaneSplitting",
                        F.Id("V"), F.Id("B"), F.Id("T")))),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text("Assume also that V is finite-dimensional and nonzero and "
                            + "that B is nondegenerate. Some x has q(x) equal to one. The vectors "
                            + "x and T(x) span a two-dimensional subspace W. Both W and its "
                            + "orthogonal complement are stable under T and have nondegenerate "
                            + "restricted forms. Their direct sum is V.")),
                        Paragraph(Text("If q vanished everywhere, polarization would force B to "
                            + "vanish. For x of value one, the two spanning vectors pair to one "
                            + "and each pairs to zero with itself. This proves their independence "
                            + "and nondegeneracy on W. The orbit relation preserves W, and "
                            + "the isometry preserves its orthogonal complement."))),
                    DescribeRole.Theorem))));
    }
}
