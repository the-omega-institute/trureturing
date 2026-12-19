using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class OrdinaryMarkedSocleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The remaining marked exponent digit is a signed socle transfer",
        H("The remaining marked exponent digit is a signed socle transfer"), Blocks(
            Describe.Lean(DescribeId.Create("ordinary-marked-socle-even"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.even_width_marked_zero"),
                H("Vanishing at even width under the specified reflection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vector supported below the width and killed by the literal shift can only have a terminal coefficient. If the width is even and the vector is fixed by reflection with sign (−1)^i at index i, the terminal coefficient equals its negative. The hypothesis excluding additive 2-torsion forces it to vanish."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-marked-socle-truncation"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_truncation_iff"),
                H("A nonzero marked socle coefficient survives precisely at full last width"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive width r, take a vector supported below r and killed by the shift at width r. Truncation to width s≤r is nonzero exactly when s=r and the terminal coefficient is nonzero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-marked-socle-factor"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.extension_kills_base_digit"),
                H("A map into the final target layer kills source p-multiples"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let n>0 and let J be an additive homomorphism from A to B. If J(A) is contained in p^(n−1)B and p^n annihilates B, then J kills pA and factors through A/pA."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-marked-socle-adjacent"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.last_layer_surjects"),
                H("Existence of preimages in the preceding final layer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For n>0, if every p-multiple in the target lies in the image of extension, every p^n multiple has a preimage that is a p^(n−1) multiple."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-marked-socle-multiple"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_exponent_transfer"),
                H("Comparing the two exponent tests using a supplied transfer identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given the stated equality between the extended lower marker and the multiple of the upper marker, multiplication by p^i gives the exact equivalence of the two vanishing tests."))), DescribeRole.Theorem),
            Paragraph(Text("Applying these finite results to actual class groups requires identifying the marker and verifying the norm and extension identities. Its relation to norms of integral golden units remains open here.")))));
}
