using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class SingleCopyNormalizedSquareDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/SingleCopyNormalizedSquare.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed success operation calibrated on two basis states and a balanced input preserves the first population of the normalized (2,1) seed. At dephasing strength η = 1/2, the normalized square changes that population.\n",
        H("A single-copy obstruction at half dephasing strength"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("single-copy-balanced-population"),
                DeclarationHandle.Create(Owner + "population_of_balanced_success"),
                H("Balanced calibration preserves the first population"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take two distinct labels in any finite basis. Use the same positive complex-linear map for all inputs. On each of the two basis projectors the map must return a positive scalar multiple of that projector, with weights s₀ and s₁. Suppose the map sends a two-slot table with diagonal (1/2, 1/2) and real symmetric coherence b to an output whose first population, divided by the success trace, is 1/2. Then on a two-slot table with diagonal (p, 1 − p) and real symmetric coherence z, its normalized first population is p.")),
                       Paragraph(Text("Positivity on rank-one probes forces the image of the symmetric coherence term to have zero real diagonal. Balanced calibration then forces s₀ = s₁, so the trace on the trace-one two-slot table is this common positive weight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("single-copy-half-square-population"),
                DeclarationHandle.Create(Owner + "half_square_population"),
                H("The normalized square has first population 17/19"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At fixed η = 1/2, the normalized (2,1) seed has diagonal entries 4/5 and 1/5 and initial coherence 2/5. Retention halves the coherence to 1/5. The retained square has first diagonal entry 17/25 and trace 19/25. Its normalized first population is 17/19."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("single-copy-positive-obstruction"),
                DeclarationHandle.Create(Owner + "normalized_square_half_impossible"),
                H("A fixed positive success map cannot reproduce the half-strength square"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the balanced calibration and both positive basis-success weight hypotheses, the map returns first population 4/5 on the witness table, for any real symmetric witness coherence z. This differs from the target population 17/19. The raw calibration and witness coherences are 1/2 and 2/5. The corresponding already-dephased coherences are 1/4 and 1/5."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("single-copy-cp-obstruction"),
                DeclarationHandle.Create(Owner + "normalized_square_half_impossible_of_cp"),
                H("The same obstruction holds for a completely positive success map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A fixed completely positive map with the same calibrated basis projectors, positive success weights and balanced normalized population also fails at η = 1/2. Its finite Kraus representation implies positivity, so the positive-map obstruction applies."))),
                DescribeRole.Theorem))));
}
