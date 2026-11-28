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
                    + "from the identity. If (V − dI)U = V − dV² for rational d with 0 < d < 3/2 "
                    + "and d ≠ 1, then d = 1/2.")),
                Paragraph(Text("Each vector belongs to a finite V-orbit span, on which V is diagonalizable. "
                    + "The number d cannot be a V-eigenvalue because every such eigenvalue has modulus one. "
                    + "The relation makes U scalar on each V-eigenspace. Choose one where its scalar u "
                    + "differs from one, and write v for the associated V-eigenvalue. Both u and v are "
                    + "roots of unity.")),
                Paragraph(Text("For d = p/q in lowest terms the scalar relation gives "
                    + "q(1 − u) = p(v − u/v). Bézout's identity makes (v − u/v)/q an algebraic integer. "
                    + "It is nonzero, and all conjugates have modulus at most 2/q. Its field norm "
                    + "forces q ≤ 2. The given range and the exclusion of one leave d = 1/2."))),
            DescribeRole.Theorem)),
        []));
}
