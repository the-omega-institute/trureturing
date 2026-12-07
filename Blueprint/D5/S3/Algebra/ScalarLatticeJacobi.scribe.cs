using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class ScalarLatticeJacobiDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The formal Jacobi identity forces an alternating finite scalar stencil on one axis to vanish.",
        H("Finite scalar lattice Jacobi rigidity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("jacobi-laurent-zero-iff"),
                DeclarationHandle.Create("D5/S3/Algebra/ScalarLatticeJacobi.jacobiLaurent_eq_zero_iff"),
                H("A zero Jacobi Laurent polynomial characterizes the zero stencil"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Over a characteristic-zero integral domain, take an alternating finitely supported scalar stencil indexed by two integer shifts. The sum of the three cyclic Laurent products is zero if and only if the stencil is zero.")),
                    Paragraph(Text("For a nonzero stencil, choose a signed extremum of its support and an extremal entry in the corresponding column. At one Laurent exponent, the two rival contributions vanish outside these extrema. The remaining coefficient is the square of the selected nonzero entry.")),
                    Paragraph(Text("The formal identity concerns one integer axis. The finite-period character test and extensions to more axes are developed in the associated experiment."))),
                DescribeRole.Theorem)
        ), []));
}
