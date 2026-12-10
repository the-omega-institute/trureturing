using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.FiniteMode;

internal sealed class BoundedStressFiltersDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Shifted Hilbert Heat Shell Filters",
        H("Shifted Hilbert Heat Shell Filters"),
        Blocks(
            Describe.Lean(DescribeId.Create("coeff-norm-bound"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressFilters.coeff_norm_bound"),
                H("Operator norm from diagonal coefficients"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A continuous linear operator with diagonal coefficients of absolute value at most M in a complex Hilbert basis has operator norm at most M. The proof applies coordinatewise norm monotonicity in the Hilbert basis representation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("complex-multiplier-coeff"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressFilters.complex_multiplier_coeff"),
                H("Actual whole-space complex diagonal action"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any complete complex Hilbert space with Hilbert basis b, any complex coefficient family a bounded in norm by a nonnegative M, and any x and basis index i, the continuous linear map formed from the real and imaginary DiagonalHeat multipliers satisfies b.repr(Ax)(i)=a(i)b.repr(x)(i). This is an operator on the full Hilbert space, with arbitrary degeneracy. It is consumed by the collar and shell proofs."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shell-filter-coeff"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressFilters.shell_filter_coeff"),
                H("Exact finite DFT selecting character"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q>0, q≤1, J nonzero, all e, x and i, the Fourier heat shell filter has coefficient q^(energy(i)-e) when the natural energies agree in ZMod J, and zero otherwise. The subtraction in this formula is integer subtraction. The selecting DFT uses the negative character, while each collar uses the positive character. This statement intentionally allows e≥J, where lower aliases exist. Mathlib supplies character orthogonality and the DFT; no independent character-orthogonality proof is retained."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shell-filter-certificate"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressFilters.shell_filter_certificate"),
                H("Positivity, contraction and uniform alias error"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 0<q<1, nonzero J and e<J, the exact DFT filter on the full Hilbert space is positive, has operator norm at most one, differs from the orthogonal energy-e projection by at most q^J in operator norm, and that shell map is a self-adjoint idempotent. On a surviving shell, congruence and e<J first imply energy≥e; only then is the exponent rewritten with natural subtraction. Every nontrivial surviving alias has energy-e≥J, giving a supremum bound independent of multiplicity. The ordered sample-weight l1 budget q^(-(8+e))/(s*t) is proved in BoundedStressSamples and consumed by the common-table noise certificate. No physical spectral realization, marked collar or original source data is constructed."))), DescribeRole.Theorem))));
}
