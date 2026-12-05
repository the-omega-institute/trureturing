using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64BoundaryCircleHeightDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coordinate height and the matrix-entry height of a rational boundary output follow from its primitive circle point and the dyadic valuation of the retention denominator.",
        H("Heights of rational boundary outputs of the two-sheet channel"),
        Blocks(Describe.Lean(
            DescribeId.Create("klein64-boundary-circle-height"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BoundaryCircleHeight.exact_heights"),
            H("Exact heights at a primitive circle point"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let m be a rational retention, of any sign, with reduced denominator q, and let (u/c, v/c) "
                    + "be a rational point of the unit circle written with u² + v² = c² and an integer Bézout "
                    + "certificate ux + vy + cz = 1 for the triple. The output coordinates are X = m·u/c and "
                    + "Z = v/c. Put D = qc/gcd(q,|u|). Then D is the least positive integer clearing both "
                    + "coordinates, and a natural multiplier clears both exactly when D divides it. The least "
                    + "positive integer clearing all sixty-four entries of the output matrix is 4D when "
                    + "2^(v₂(q)+1) divides u and 8D otherwise, and the clearing multipliers are exactly its "
                    + "multiples.")),
                Paragraph(Text(
                    "Write m = p/q in lowest terms with p an integer. A primitive Pythagorean triple has odd "
                    + "hypotenuse c, coprime legs of opposite parity, and v coprime to c. Writing g = gcd(q,|u|), "
                    + "q = gQ and u = gU gives the primitive coordinate triple (pU, Qv, Qc). The frozen "
                    + "entry-height theorem then selects 4Qc exactly when Qc and Qv are odd and pU is even. "
                    + "Coprimality of p and q, together with the parity of the legs, reduces this to Q odd and "
                    + "U even, which is the divisibility of u by 2^(v₂(q)+1).")),
                Paragraph(Text(
                    "The circle equation is needed: for m = 3 and (u, v, c) = (1, 3, 3) the certificate holds "
                    + "and the formula gives 3, but X = Z = 1 is already cleared by 1. Primitivity is needed: "
                    + "for m = 1 and the non-primitive triple (6, 8, 10) the coordinates are 3/5 and 4/5, "
                    + "cleared by 5, whereas the formula gives 10. The formula uses the reduced denominator: "
                    + "with m = 1 written as 2/2 at the point (3/5, 4/5), the denominator 2 in place of 1 would "
                    + "give 10 instead of the true height 5. At the poles (0, ±1) the two heights are 1 and 4; "
                    + "at the points (±1, 0) they are q and 8q; for m = 0 the coordinate height is c."))),
            DescribeRole.Theorem))));
}
