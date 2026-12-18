using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class OrdinaryMarkedSocleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The remaining marked exponent digit is a signed socle transfer",
        H("The remaining marked exponent digit is a signed socle transfer"), Blocks(
            Describe.Lean(DescribeId.Create("ordinary-marked-socle-even"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.even_width_marked_zero"),
                H("The even-width cyclic socle has no reflection-fixed marker"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal rotation-defect shift kills every coefficient except the last. At even width that coefficient has odd reflection sign and vanishes in an odd-primary group."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-marked-socle-truncation"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_truncation_iff"),
                H("A nonzero marked socle coefficient survives precisely at full last width"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the quotient chart, the actual marker is supported at the last basis position. Truncating any position removes it; full width preserves it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-marked-socle-factor"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.extension_kills_base_digit"),
                H("Actual trace image and top exponent kill the lower p-multiples"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the upper class exponent divides p to depth n and extension has image in its final additive layer, the map factors through the actual base mod-p class quotient. The lower group itself need not have exponent p at the critical width."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-marked-socle-adjacent"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.last_layer_surjects"),
                H("Adjacent extension carries the final additive layer onto the next"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the adjacent image is all p-multiples, multiplying before extension exhibits every element in the next final additive layer. Its cyclic width cannot increase."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinary-marked-socle-multiple"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle.marked_exponent_transfer"),
                H("The precise above-threshold exponent is read by a lower marked extension"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The higher marked exponent test is equivalent to the smaller exponent test on the extended lower marker, after consuming the actual trace equality. The class-field realization of that equality is written."))), DescribeRole.Theorem),
            Paragraph(Text("Written arithmetical interpretation, not a Lean endpoint. In the genuine split golden anti-ray tower let A_n be the ordinary p-class group in its cyclic rotation carrier. Write r for the nilpotent width of A_1 modulo p and s_n for the width of the last additive layer p^(n-1) A_n. Under the ordinary class exponent and sharp extension-image hypotheses, the upper marker has exponent from n-1 to n when the companion depth is one. The upper marker is the p-part of the class of the product of the actual two ramified primes. Relative norm sends it to the lower marker because the relative residue degrees are one. Since rotation fixes the marker, extension back is multiplication by the relative degree. Extension from layer one therefore tests precisely the last exponent digit, while its image is the entire last additive layer. Reflection fixes the marker, so at even r it cannot have the odd socle sign. The upper exponent is exactly n-1 at all such widths, including the even critical width.")),
            Paragraph(Text("At odd width the finite last-layer test uses the supplied nonzero base marker and the full supported terminal width. Applying the test to actual class groups requires proofs of the norm and extension identities and an identification of the base marker. The relation of that marker to norms of integral golden units remains an arithmetic question in this delivery.")),
            Paragraph(Text("Adjacent ordinary extension sends the last additive layer onto the next, hence its width is nonincreasing. With companion depth one the extra bit can disappear once but cannot reappear. No class group of an actual Wall-Sun-Sun prime has been evaluated; this is a conditional tower restriction with a checked algebraic core, not settlement of the original problem.")))));
}
