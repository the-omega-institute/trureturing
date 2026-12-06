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
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Entropy/reeb2011hilbert")),
                Blocks(
                    Paragraph(Text("Let A and B be positive definite matrices of the same finite size and let L be at least one. Balanced acceptance asks for two positive semidefinite effects and a positive semidefinite residual, two strictly positive matching trace weights, and the two exact spin-balance equations. It is possible precisely when some pair of generalized eigenvalues satisfies L squared times the smaller value at most the larger. The two indices may coincide at L equal to one. The zero-dimensional formulation has no accepting outcome and no eigenvalue witness.")),
                    Paragraph(Text("Whitening B by its positive square root and diagonalizing the normalized A gives a common congruence. Every nonzero positive semidefinite effect has paired trace ratio between the extreme generalized eigenvalues. The exact balance equations make the two ratios differ by a factor L squared. For sufficiency, mix two diagonal eigenline effects with nonnegative weights to realize that factor, scale their masses to balance both inputs, and pull them back through the inverse congruence. A final common reduction fits both effects into a single POVM. At L equal to one a common eigenline effect already supplies the two equal ratios.")),
                    Paragraph(Text("In positive dimension the criterion specializes Reeb, Kastoryano and Wolf, Theorem 21, Eq. (82), and Proposition 1, Eq. (9). Independently normalize the two inputs by their traces and take the two diagonal target states with weights (1, L) and (L, 1), each divided by 1 + L. Their projective distance is twice log L. The two accepting trace weights are the diagonal entries of a positive success map, and pulling back the diagonal projections of a conversion and reducing its overall scale gives the two effects and the residual. The Walsh application and rational replay are in the-omega-institute/trureturing-experiments at 5aa9eab628f81e93cb613cc219952485bdc57ff1, experiments/quantum-geometry/walsh-carried-clock."))),
                DescribeRole.Theorem)
        ), []));
}
