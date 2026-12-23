using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile;
internal sealed class LowFlagMassDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An orthogonal phase recorder has a total budget bound.", H("A total budget bound for phase records"),
        Blocks(Describe.Lean(DescribeId.Create("total-punctured-mass"),
            DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/LowFlagMass.total_punctured_mass_sq_le"),
            H("Total nonconstant mass of a stochastic phase recorder"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For N labels and M possible flag values, the squared sum of absolute nonconstant coefficients is at most (N−1)(M−1)N². The constant character contributes exactly N across all flags. Orthogonality identifies the full square mass; stochastic weights have square at most themselves, and removing the constant character removes at least N²/M of the square mass. A second application of Cauchy–Schwarz converts the remaining square mass to the sum of absolute coefficients.")),
                Paragraph(Text("In the existing signed ribbon transport with invertible retained pairing and vanishing cross action on the shift image, the spectator multiplier is independent of the branch and cancels against the fully recorded norm. The bound then concerns the sum of the probability-weighted norms, not the worst occupied branch. This interpretation is written; the Lean declaration concerns the finite coefficient bound."))),
            DescribeRole.Theorem))));
}
