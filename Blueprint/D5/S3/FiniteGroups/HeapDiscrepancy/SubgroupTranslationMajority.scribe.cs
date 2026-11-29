using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class SubgroupTranslationMajorityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/SubgroupTranslationMajority";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When do frequently agreeing translation rows determine a subgroup homomorphism?",
        H("Majority correction for subgroup translation rows"),
        Blocks(
            Paragraph(Text("Let G be a finite group, H any group, K a subgroup of G and p a map " +
                "from G to H. In row h, compare the values p(hx)p(x)⁻¹ at all ordered pairs of inputs x and y. " +
                "The disagreement count includes each ordered pair with distinct row values.")),
            Describe.Lean(DescribeId.Create("translation-majority-cutoff"),
                DeclarationHandle.Create(Module + ".existsUnique_strictMajority_of_disagreement"),
                H("A finite-size two-thirds majority threshold"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For n at least two and m the floor of 2n/3, the cutoff is 2m(n−m). " +
                    "For n equal to one, the cutoff is one. Below this count the unique largest fiber contains " +
                    "strictly more than two thirds of the sample. A split of sizes m and n−m shows why " +
                    "equality at the cutoff can fail in the general finite-sample statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("translation-row-stability"),
                DeclarationHandle.Create(Module + ".card_mul_rowDisagreements_le"),
                H("Every subgroup row is bounded by twice the mean"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Translating both inputs by k preserves the number of ordered pairs. " +
                    "After translation, a disagreement in row h belongs to the union of the disagreement " +
                    "sets for rows hk and k. Summation over k uses the permutation k ↦ hk of K."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("translation-row-coherence"),
                DeclarationHandle.Create(Module + ".existsUnique_majorityHom"),
                H("The row modes compose"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When each row has a value on strictly more than two thirds of the " +
                    "inputs, the agreement sets for rows h, k and hk have a common input after translating " +
                    "the first set by k. The product rule at that input makes the modes multiplicative."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("translation-majority-correction"),
                DeclarationHandle.Create(Module + ".majority_correction"),
                H("Correction from the subgroup average"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Twice the total disagreement must be below the subgroup order times " +
                    "the finite-size cutoff. The unique correcting homomorphism is injective whenever p is " +
                    "injective. Indeed, an identity derivative at one input gives p(hx) = p(x), hence h = 1 " +
                    "by injectivity and cancellation. Mean agreement strictly above 7/9 implies the cutoff " +
                    "condition. The bound is sharp for a single unrestricted sample."))),
                DescribeRole.Theorem),
            Paragraph(Text("In the quaternion cover calculation, this supplies the left-translation " +
                "correction for the even subgroup. Passing to opposite groups gives the right counterpart. " +
                "The affine recovery and the discrepancy classification use additional arguments. " +
                "[Quaternion cover calculation](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7251858689)"))),
        []));
}
