using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class FiniteOrderContrastDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When does a relation between finite-order complex endomorphisms force a rational coefficient?",
        H("Rational contrast for finite-order endomorphisms"),
        Blocks(Describe.Lean(DescribeId.Create("finite-order-contrast"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/AURICOmega/FiniteOrderContrast.rational_eq_half_of_endomorphisms_of_ne_one"),
            H("The coefficient is one half"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let U and V have finite order on a complex vector space and let U differ "
                    + "from the identity. If (V − dI)U = V − dV² for rational d with 0 < d < 2 "
                    + "and d ≠ 1, then d = 1/2.")),
                Paragraph(Text("Each vector belongs to a finite V-orbit span, on which V is diagonalizable. "
                    + "The number d cannot be a V-eigenvalue because every such eigenvalue has modulus one. "
                    + "The relation makes U scalar on each V-eigenspace. Choose one where its scalar u "
                    + "differs from one, and write v for the associated V-eigenvalue. Both u and v are "
                    + "roots of unity.")),
                Paragraph(Text("For d = p/q in lowest terms the scalar relation gives "
                    + "q(1 − u) = p(v − u/v). Bézout's identity makes a = (v − u/v)/q "
                    + "a nonzero algebraic integer. Some conjugate of a has modulus at least one. "
                    + "The same embedding bounds both |pa| and |qa| by two, since 1 − u and v − u/v "
                    + "are differences of roots of unity. Thus p and q are at most two. "
                    + "Positivity, the strict upper bound and the exclusion of one leave d = 1/2.")),
                Paragraph(Text("On the complex line, U = −I and V = I satisfy the relation at d = 1. "
                    + "For d = 2, take U = −I and V = vI for a primitive sixth root v. "
                    + "Then v² − v + 1 = 0, so both sides are (2 − v)I. "
                    + "These examples give the excluded value one and the sharp upper cutoff two."))),
            DescribeRole.Theorem)),
        []));
}
