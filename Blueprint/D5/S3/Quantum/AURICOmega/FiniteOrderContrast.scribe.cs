using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class FiniteOrderContrastDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which rational coefficients can occur in the reflection relation between finite-order complex endomorphisms?",
        H("Rational contrast for finite-order endomorphisms"),
        Blocks(Describe.Lean(DescribeId.Create("finite-order-contrast"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/AURICOmega/FiniteOrderContrast.abs_rational_coefficient_of_endomorphisms"),
            H("The three possible absolute coefficients"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let U and V have finite order on a complex vector space, with U "
                    + "different from the identity. For rational d satisfying (V − dI)U = V − dV², "
                    + "the absolute value of d is one half, one or two.")),
                Paragraph(Text("At d = 0 the identity reads VU = V, and invertibility forces U = I. "
                    + "Replacing V with −V reverses the sign of d and preserves finite order. For "
                    + "positive d different from one, decompose each finite orbit span into "
                    + "V-eigenspaces. The relation determines U there. A nonidentity scalar u "
                    + "and the associated eigenvalue v are roots of unity. If d = p/q is reduced, "
                    + "q(1 − u) = p(v − u/v). Integrality and the bounds on complex conjugates "
                    + "give p,q ≤ 2. The two unequal coprime pairs give d = 1/2 or d = 2.")),
                Paragraph(Text("Let ζ be a primitive sixth root of unity. On the complex line, "
                    + "the scalar pairs (U,V) = (ζ,ζ⁻¹), (−1,1), (−1,ζ) realize d = 1/2, 1, 2, "
                    + "respectively. Negating V realizes each negative coefficient."))),
            DescribeRole.Theorem)),
        []));
}
