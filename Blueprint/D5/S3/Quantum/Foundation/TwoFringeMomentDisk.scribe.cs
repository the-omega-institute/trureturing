using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation;

internal sealed class TwoFringeMomentDiskDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Foundation/TwoFringeMomentDisk.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which pair of complex fringe readings can the same positive phase distribution produce at unit and double gain?",
        H("The disk of two complex fringe moments"),
        Blocks(
            Describe.Lean(DescribeId.Create("quadratures"), DeclarationHandle.Create(Module + "quadratures"),
                H("Four measured coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Put the real and imaginary parts of the first and second complex fringes in the coordinate order of TrigonometricMomentGap.body. Each deterministic phase z contributes the pair (z,z²). The original body takes the real convex hull of these four-coordinate points."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("chord"), DeclarationHandle.Create(Module + "OnChord"),
                H("A law supported on two circle points"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("OnChord gives two unit complex numbers and a weight p between zero and one. Their weighted mean is m and their weighted second moment is n. Repeated points and zero weights include a single deterministic phase."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("disk"), DeclarationHandle.Create(Module + "disk_and_chord"),
                H("Exact disk and sharp support counts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Quantum/bultheeldaruisgonzalezvera2009szegoradau")),
                Blocks(
                    Paragraph(Text("At fixed m, the allowed second moment n satisfies |n−m²|≤1−|m|². Equality holds exactly when at least one law supported on at most two phases produces the specified pair. For |m|<1 choose a unit direction u whose square has the phase of n−m². The intersections m+tu with the unit circle give both endpoints. Their unique barycentric weights give mean m. When |m|=1 the law is deterministic.")),
                    Paragraph(Text("For an interior pair, prescribe any phase z. Subtract a mass a at z from both moments before dividing by 1−a. The continuous residual disk test changes from strictly inside at a=0 to strictly outside at a=1 after clearing denominators. An intermediate root gives a positive a<1 and a boundary residual with two phases. The reverse boundary implication excludes a representation on fewer than three distinct phases for the interior. Three is the minimum number of phases among matching laws. A physical source can use a different law with more phases. This is the degree-two case of classical positive quadrature with a prescribed node.")),
                    Paragraph(Text("For the experiment the two settings use the same random phase multiplied by calibrated gains one and two. Each complex fringe is divided by its own independently calibrated nonzero baseline. For certified complex error radii e₁,e₂ around estimates m̂,n̂, the triangle inequality applied to n−m² and |m|≤1 gives the written exclusion test |n̂−m̂²|+|m̂|²−1 > e₂+2e₁(1+|m̂|). Meeting it excludes every shared positive drive in the stated calibration model. An instrumental phase change or a gain-dependent law changes the model."))),
                DescribeRole.Theorem))));
}
