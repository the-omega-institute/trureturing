using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class SharedProductPhaseLawDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/SharedProductPhaseLaw.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A shared phase rotation realizes prescribed real moments on pairs with equal phase products.",
        H("Laws on pairs of equal-product phase tuples"),
        Blocks(
            Result("support-map-of-compact", "support_map_of_compact", "Support under a continuous map",
                "For a measure on a compact second-countable Borel space and a continuous map to a Hausdorff Borel space, the support of the pushforward is the image of the support. Compactness makes the image closed. Every neighborhood of an image point has a preimage of positive measure."),
            Describe.Lean(DescribeId.Create("shared-phase-law"), DeclarationHandle.Create(Prefix + "sharedPhaseLaw"),
                H("The shared rotation law"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive tuple lengths h and k, start with independent product-one tuples and one independent Haar circle phase u. Multiply the first tuple by u^k and the second by u^h. Each product-one law mixes normalized Haar probability with the uniform permutation law of a normalized root word, using permutation weight (d−1)/(2d) at tuple length d."))),
                DescribeRole.Definition),
            Result("shared-phase-law-support", "sharedPhaseLaw_support", "Support on the equal-product set",
                "The shared rotation gives the two tuples the same product. Every equal-product pair arises this way by taking an hk-th root of that product. The source probability has full support, so the support of the pushforward is exactly the equal-product set."),
            Result("shared-phase-law-real-left-mean", "sharedPhaseLaw_real_left_mean", "Real pair moments on the first tuple",
                "For positive h and k, the first-tuple mean is zero for products and one for a same-index quotient. For a quotient of distinct coordinates it is −1/(2h)."),
            Result("shared-phase-law-real-right-mean", "sharedPhaseLaw_real_right_mean", "Real pair moments on the second tuple",
                "For positive h and k, the second-tuple mean is zero for products and one for a same-index quotient. For a quotient of distinct coordinates it is −1/(2k)."),
            Result("shared-phase-law-real-pair-mul", "sharedPhaseLaw_real_pair_mul", "Mixed real pair moments for unequal lengths",
                "For positive unequal h and k, the mean of the product of any two real pair readouts, one from each tuple, equals the product of their prescribed means. The common Haar rotation removes every nonzero character. The potential cancellation between two nonzero pair harmonics requires h = k."))));

    private static DocumentBlock Result(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
