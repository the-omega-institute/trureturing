using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.RomanivClear;

internal sealed class RomanivClearExtensionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Factorization/RomanivClear/Extensions.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/romaniv2026clearrings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime and monic polynomial localizations preserve a comaximal obstruction to unit multipliers.",
        H("Preserving the obstruction under polynomial localization"),
        Blocks(
            Describe.Lean(DescribeId.Create("romaniv-q24-obstruction"),
                DeclarationHandle.Create(Prefix + "Obstruction"),
                H("Obstructing pair"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Both entries a and b are nonunits and admit a Bézout relation. For every unit u, the element a + bu is a nonunit."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-q24-base"),
                DeclarationHandle.Create(Prefix + "polynomial_obstruction"),
                H("A polynomial obstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Over any commutative domain the variable X and X² + 1 are comaximal nonunits. Units in the polynomial ring are constants. The coefficient of X² prevents an equation X + (X² + 1)U = V between polynomial units."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("romaniv-q24-away-map"),
                DeclarationHandle.Create(Prefix + "intoAway"),
                H("The constant-polynomial map"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Send a scalar to its constant polynomial, then to the localization at the powers of P."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("romaniv-q24-away-injective"),
                DeclarationHandle.Create(Prefix + "intoAway_injective"),
                H("The localization embedding"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Over a domain, the powers of a nonzero polynomial are nonzero divisors. The localization map and the constant-polynomial map are both injective."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("romaniv-q24-prime-away"),
                DeclarationHandle.Create(Prefix + "primeAway"),
                H("Localization at a prime polynomial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let P be prime of positive degree in the polynomial ring over a commutative domain. A numerator of a unit in the localization divides a power of P and is associated to a power of P. A constant with this property is a unit in the coefficient ring.")),
                    Paragraph(Text("Clearing denominators in an equation a + bU = V for localized units U and V gives a sum of three scalar multiples of powers of P. Substitution of P into a polynomial is injective by the degree-of-composition formula. Thus the three terms can be compared as monomials in an independent indeterminate. Equal exponents give an old unitizer. Any unequal pattern leaves an isolated nonzero coefficient or forces b to divide a, contradicting the comaximal nonunit condition."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("romaniv-q24-monic-away"),
                DeclarationHandle.Create(Prefix + "monicAway"),
                H("Localization at a monic polynomial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let P be monic in the polynomial ring over a commutative domain. A divisor of a power of P has unit leading coefficient, so a constant that becomes a unit was a unit already.")),
                    Paragraph(Text("Clearing denominators in an equation a + bU = V gives an equality of three polynomials with leading coefficients a, bu and v for coefficient-ring units u and v. At the largest degree, a unique term cannot cancel. A tie of two gives a unit a, a unit b, or divisibility of a by b. Comaximality rules out the divisibility case. A tie of all three gives the old forbidden equation a + bu = v."))),
                DescribeRole.Theorem))));
}
