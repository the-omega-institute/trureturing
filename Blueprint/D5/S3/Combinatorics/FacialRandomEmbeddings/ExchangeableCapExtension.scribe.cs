using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class ExchangeableCapExtensionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The literal retained-pin cap law has an exact finite exchangeability frontier.",
        H("Finite exchangeability of the capped diamond law"),
        Blocks(
            Describe.Lean(DescribeId.Create("diamond-cap-literal-fiber"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension.fiber_is_literal_sum"),
                H("Suffix marginalization sums every labelled suffix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The suffix list enumerates the numbers of caps with multiplicity. The two branches at each step keep the original cap count or add one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-cap-literal-extension"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension.literal_extension_iff"),
                H("The sharp extension length for the actual deficit-ten mask counts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix at least two retained caps and let m≥3 be the number of other sites. Use the literal counts of original flags with an exact cap mask and deficit ten beyond the retained caps. Divide out the common positive factor. Nonnegative weights depending only on the total cap count extend all these mask weights across r new sites with positive total mass exactly when r≤floor(7(m−1)/9). Zero observed triple mass forces the relevant extension weights above two marks to vanish. The three remaining equations force the singleton weight to be 252(m−1)−324r, and the empty and two-cap weights admit nonnegative choices at every allowed r."))),
                DescribeRole.Theorem))));
}
