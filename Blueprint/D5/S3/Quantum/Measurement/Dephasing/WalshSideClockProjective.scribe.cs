using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class WalshSideClockProjectiveDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective feasibility for general side-state pairs.",
        H("The projective threshold for a fixed side measurement"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("walsh-side-clock-projective-feasibility"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/WalshSideClockProjective.feasible_iff"),
                H("The generalized spectrum determines balanced acceptance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let A and B be positive definite matrices of the same finite size and let L be at least one. Balanced acceptance asks for two positive effects with a positive semidefinite residual, two positive matching probabilities, and the two exact spin-balance equations. It is possible precisely when some two generalized eigenvalues satisfy L squared times the smaller value at most the larger. The zero-dimensional formulation has no accepting outcome and no eigenvalue witness.")),
                    Paragraph(Text("Whitening B by its positive square root and diagonalizing the normalized A gives a common congruence. Every positive effect has paired trace ratio between the extreme generalized eigenvalues. The exact balance equations make the two ratios differ by a factor L squared. For sufficiency, mix two diagonal eigenline effects with nonnegative weights to realize that factor, scale their masses to balance both inputs, and pull them back through the inverse congruence. A final common reduction fits both effects into a single POVM. At L equal to one a common eigenline effect already supplies the two equal ratios."))),
                DescribeRole.Theorem)
        ), []));
}
