using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class PolynomialDegreeReesComponentsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesComponents.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimal degree Rees components have full dimension under a common-dimension hypothesis and meet the special fiber.",
        H("Dimension and special-fiber incidence for degree Rees components"),
        Blocks(Describe.Lean(DescribeId.Create("minimal-prime-degree-rees-full-dimension-incidence"),
            DeclarationHandle.Create(Owner + "minimalPrime_degreeRees_fullDimension_incidence"),
            H("Full dimension and incidence of every minimal Rees component"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text(
                    "Let k be a field, S a finite-type commutative k-algebra, and I an ideal of S[X]. " +
                    "Write T for S[X]/I and D for its degree Rees ring with parameter t. Suppose " +
                    "every quotient T/b for a minimal prime b of T has dimension r. For every " +
                    "minimal prime P of D, the dimension of D/P equals r + 1 and the dimension of D. " +
                    "There is a prime Q minimal over the parameter ideal (t) with P contained in Q.")),
                Paragraph(Text(
                    "The Laurent classification expresses P as the contraction of the extension " +
                    "of a minimal prime b of T to T[t, t⁻¹]. Quotienting the Laurent ring by that " +
                    "extension gives a common principal localization of D/P and T[t]/bT[t]. " +
                    "The inverted elements are the classes of the Rees parameter and of the " +
                    "polynomial variable. Both classes are nonzero. Since both quotients are " +
                    "affine domains, their dimensions equal the dimension of the common " +
                    "localization. The polynomial quotient is isomorphic to (T/b)[t], whose " +
                    "dimension is r + 1.")),
                Paragraph(Text(
                    "Every finite strict prime chain of D lies above a minimal prime contained in " +
                    "its first prime. The quotient by that minimal prime carries a strict chain " +
                    "of the same length, so the dimension of D is at most r + 1. The quotient " +
                    "map to D/P gives the reverse bound.")),
                Paragraph(Text(
                    "The constant-coefficient map modulo b annihilates P because every coefficient " +
                    "of a polynomial in the Laurent extension belongs to b. It therefore descends " +
                    "to a map from D/P to the domain T/b and sends the parameter to zero. The " +
                    "parameter is a nonunit in D/P. It is regular in D because multiplication " +
                    "by the variable in T[t] is injective. The full-dimensional special-fiber " +
                    "incidence theorem now gives Q for the actual parameter ideal.")),
                Paragraph(Text(
                    "This gives the minimal-component incidence step in Question 2.18 of " +
                    "Cummings and Da Silva. <https://arxiv.org/html/2612.22507v1#S2.E18>"))),
            DescribeRole.Theorem))));
}
