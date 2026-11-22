using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Ising;

internal sealed class IsingNegativeSectorCoverageDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unshifted energy grades and Ising cyclic coverage of the actual negative twisted sector.",
        H("Ising Coverage of the Negative Twisted Sector"),
        Blocks(
            Paragraph(Text("Let D be lattice data with a unit Gram determinant proof hu. Write V₋ for "
                + "paritySpace D hu (−1), the actual negative parity submodule of the twisted tensor carrier.")),
            Entry("ising-negative-total-grade", "totalGrade", "Total-energy grade",
                "The grade G(d) for an integer d is the inverse image in V₋ of the ambient "
                + "actualTensorL0 eigenspace at d.", DescribeRole.Definition),
            Entry("ising-negative-occupation-grade", "totalGrade_eq_occupation", "Occupation number",
                "At rank 24 and for d ≥ 2, G(d) is the inverse image in V₋ of actualGrade at "
                + "occupation weight 2d − 3."),
            Entry("ising-negative-low-grades", "totalGrade_eq_bot_of_lt_two", "Grades below two",
                "At rank 24, G(d) is zero for every integer d < 2."),
            Entry("ising-negative-finite-grade", "totalGrade_finite", "Finite grades",
                "At rank 24, G(d) is finite dimensional for every integer d."),
            Entry("ising-negative-exhaustive-grades", "iSup_totalGrade", "Algebraic exhaustion",
                "At rank 24, the algebraic sum of G(d) over nonnegative integers d is all of V₋."),
            Entry("ising-negative-mode", "negativeMode", "Odd Virasoro mode",
                "For a charge a and a complex parameter s, take coefficient n + 1 of the actual "
                + "norm-four fixed source on the negative parity slice.", DescribeRole.Definition),
            Entry("ising-negative-mode-shift", "negativeMode_mem_totalGrade", "Total-energy shift",
                "Assume the real Gram matrix is positive definite, D has rank 24 and no norm-two "
                + "charges, B(a,a) = 4, and s² = 1. Mode n sends G(e) to G(e − n) for all integers n and e."),
            Describe.Lean(DescribeId.Create("ising-negative-finite-sum"),
                DeclarationHandle.Create(Prefix + "exists_finite_sum_cyclic_negative"), H("Cyclic coverage of V₋"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume the real Gram matrix is positive definite, D has rank 24 "
                    + "and no norm-two charges, B(a,a) = 4, and s² = 1. Every vector of V₋ is a finitely "
                    + "supported sum indexed by highest-weight vectors in nonnegative integer grades "
                    + "with highest weights 0, 1/2, or 1/16. Each summand lies in the cyclic submodule of its "
                    + "generator for this axis. The inherited adjoint law is supplied by "),
                    Ref("D5/S3/VertexAlgebra/HalfFock/NormFourAxisAdjoint.ising_mode_adjoint"),
                    Text("."))), DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string heading, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
