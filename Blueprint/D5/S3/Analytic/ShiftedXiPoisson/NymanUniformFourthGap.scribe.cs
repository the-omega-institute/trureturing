using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanUniformFourthGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized fourth-gap lattice sum has a uniform weighted error bound.",
        H("Uniform fourth-gap lattice error"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fourth-gap-uniform-lattice-error"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGap.fourthGap_uniform_lattice_error"),
                H("Uniform error with a geometric fourth rate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Fix three real face exponents α, β and γ. For every positive integer k "
                        + "and real 0 ≤ r ≤ 1, let λ = k(1 − r). The normalized lattice sum H is "
                        + "k⁻³ times the sum of rⁿ⁴ exp((αn₁ + βn₂ + γn₃)/k) over nonnegative "
                        + "integer quadruples with total k. The zero-th power is one, including at r = 0. "
                        + "Let A be the tetrahedral probability average with fourth exponent −λ. "
                        + "There is a real C ≥ 0 depending only on α, β and γ such that "
                        + "(1 + λ)|H − A/6| ≤ C/k for all these k and r.")),
                    Paragraph(Text(
                        "For independent rate-one exponential random variables, the kth moment of a "
                        + "weighted sum of the coordinates is k! times the complete homogeneous "
                        + "polynomial in the weights. Radial factorization evaluates the same moment "
                        + "as (k + 3)! times the affine kth-power coordinate integral. The coordinate "
                        + "simplex has volume 1/6. The integral identity also follows from de Boor's "
                        + "Genocchi–Hermite formula (52) applied to a monomial.")),
                    Paragraph(Text(
                        "Put t = λx₄ and write the affine function as 1 + u. Its fourth-rate term "
                        + "contributes exactly −t/k to u. Keeping the maximal base in the difference "
                        + "of powers gives a pointwise error bounded by a multiple of exp(−t/2)/k "
                        + "for sufficiently large k. The tetrahedral endpoint theorem bounds the "
                        + "integral of exp(−t/2) by a multiple of 1/(1 + λ). Boundedness covers the "
                        + "smaller cutoffs, and the factorial prefactor contributes another error "
                        + "of the same order.")),
                    Paragraph(Text(
                        "The estimate applies at zero spectral argument before the depth integral. "
                        + "The weights can reach either endpoint r = 0 or r = 1 at any cutoff."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpoint")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexGapMass")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting"))
        ]));
}
