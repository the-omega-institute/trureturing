using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class CurvedLatticeCoercivityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One of the two fundamental axes gives the greatest curvature-to-momentum ratio on the anisotropic integer lattice.",
        H("The sharp curved torus lattice ratio"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-curved-lattice-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/CurvedLatticeCoercivity.sharp_lattice_bound"),
                H("A fundamental axis attains the lattice bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let the horizontal squared momentum be its positive lattice scale times the sum of the squares of the first two integer coordinates. Let the vertical squared momentum be its positive scale times the square of the third. For a nonzero mode evaluate the polynomial four minus eleven times the vertical fraction plus eight times its square, and divide by the total squared momentum.")),
                    Paragraph(Text("The sharp upper bound is the larger of four divided by the horizontal scale and one divided by the vertical scale. The corresponding fundamental axis attains it. Every mode with positive horizontal and vertical contributions has strict inequality.")),
                    Paragraph(Text("The chord bound controls the angular weight. A positive horizontal or vertical squared momentum lies at least one lattice step from zero. Combining both gaps gives the stronger sum-of-squares bound, whose strict inequality for mixed modes excludes every oblique maximizer. The experiment uses the ratio to bound the reduced metric kinetic form."))),
                DescribeRole.Theorem)
        ), []));
}
