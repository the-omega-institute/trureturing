using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellMassDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellMass";

    private static readonly LibraryNoteRef BookProof =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease");

    private static readonly LibraryNoteRef WrappedExponential =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/jammalamadakakozubowski2001wrappedexponential");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equal-mass phase of the Cauchy cell",
        H("Equal-mass phase of the Cauchy cell"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-geometric-alias-mass"),
                DeclarationHandle.Create(Owner + ".aliasMass_eq_geometric"),
                H("The normalized alias mass is geometric on the half-open phase arc"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(WrappedExponential, BookProof),
                Blocks(Paragraph(Text("For a phase in (0,P], the nonnegative integer aliases "
                    + "form a geometric series and all negative integer aliases vanish. "
                    + "At the upper endpoint, the alias of frequency zero has weight zero by "
                    + "the Cauchy cell support convention. At P = 2π the interior formula "
                    + "agrees with the wrapped exponential density after scaling by 2π for "
                    + "probability Haar measure."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-explicit-equal-mass-phase"),
                DeclarationHandle.Create(Owner + ".aliasMass_eq_one_iff"),
                H("Unit mass on the half-open arc characterizes an explicit phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The geometric mass equation determines the phase by a "
                    + "logarithm. The unique solution lies in the open arc, so the seam "
                    + "representative at P also has mass different from one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-unique-equal-mass"),
                DeclarationHandle.Create(Owner + ".exists_unique_aliasMass_eq_one"),
                H("The open phase arc contains exactly one phase of unit mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("Solve the geometric mass formula for the phase using "
                    + "the logarithm. The strict exponential tangent inequalities place "
                    + "this solution between the endpoints. Exponential injectivity gives "
                    + "uniqueness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-density-fourier-integral"),
                DeclarationHandle.Create(Owner + ".integral_density_exp_I"),
                H("The exponential mixture gives the scalar Cauchy kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(WrappedExponential),
                Blocks(Paragraph(
                    Text("For λ > 0, equation (5) gives the density λ exp(−λu) for u > 0, "
                        + "and equation (6) gives the characteristic function "
                        + "φ(t) = (1 − it/λ)⁻¹ for all real t. "
                        + "Here λ = 1/b and t = x. Support reduces the full-line integral to "
                        + "the positive half-line, and the value at u = 0 is immaterial for "
                        + "Lebesgue integration. Apply "),
                    Ref("D5/S3/Analytic/Fourier/ExponentialWindowComparison.kernel_eq_exponential"),
                    Text(" at width A = 2b with coordinates (x,0), so 2/A = 1/b."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-equal-mass-kernel-separation"),
                DeclarationHandle.Create(Owner + ".equalMass_kernel_separation"),
                H("At unit lag the alias kernel has larger norm when its mass is at least one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(
                    Paragraph(Text("At unit lag every alias phase agrees by periodicity, so "
                        + "the alias kernel has modulus equal to its mass when the mass is at "
                        + "least one. The continuous mixture has modulus strictly below one "
                        + "for positive width.")),
                    Paragraph(Text("In the written proof at P = 2π, the normalized alias "
                        + "mass is the trace of the unit-cell alias symbol. The unit-mass "
                        + "crossing gives trace zero after subtracting the continuous mixture. "
                        + "The proof uses continuous kernel extensions to turn the scalar "
                        + "discrepancy at (1,0) into operator nonzeroness before proving "
                        + "strictness of phase averaging."))),
                DescribeRole.Theorem))));
}
