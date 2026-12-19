using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Episturmian;

internal sealed class PalindromicCutAddressesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Episturmian/PalindromicCutAddresses.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Palindromic cut addresses", H("Palindromic cut addresses"),
        Blocks(
            Node("weight", "weight", "The length of the image of the current directive letter by the preceding morphisms.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("weight-unbounded-of-directive-changes", "weight_unbounded_of_directive_changes", "Every cut has a larger directive-image weight if an adjacent directive change occurs beyond every level.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("weight-unbounded-of-aperiodic", "weight_unbounded_of_aperiodic", "A positive eventual period is excluded. An eventually constant directive would give a constant tail whose image is periodic, so there are arbitrarily late changes and the weights exceed every cut.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("leastlevel", "leastLevel", "The first directive level whose first image block extends strictly past the cut.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("leastlevel-le-iff", "leastLevel_le_iff", "The least level is at most the tested level exactly when the weight at that level exceeds the cut.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("cut-address-existsunique", "cut_address_existsUnique", "At every level exactly one half-open image interval contains the cut.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("cutindex", "cutIndex", "The index of the unique block containing the original cut at this directive level.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("cutoffset", "cutOffset", "The distance from the beginning of that block to the original cut.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("cutindex-spec", "cutIndex_spec", "The original cut belongs to the half-open interval of the selected index.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("cutindex-eq-of-bounds", "cutIndex_eq_of_bounds", "Any block whose start and end bound the cut in the half-open convention has the selected index.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("cut-first-block-iff", "cut_first_block_iff", "From the least level onward the cut lies in the first block and its offset is the original cut.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("cutoffset-lt-of-lt-leastlevel", "cutOffset_lt_of_lt_leastLevel", "Before the least level the local offset is strictly below the original cut.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("secondchild", "secondChild", "The child number is zero when the offset is below the first child weight and one otherwise.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("cut-child", "cut_child", "An elementary image interval splits this cut into its child index, residual offset and, for a second child, the associated letter.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("secondchild-eq-zero-of-leastlevel-le", "secondChild_eq_zero_of_leastLevel_le", "At every level from the least level onward the cut takes the first child.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("secondchild-eq-one-before-leastlevel", "secondChild_eq_one_before_leastLevel", "When the least level is positive, the step immediately below it takes the second child.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("markedlift", "MarkedLift", "The zero child uses the marked boundary lift. The one child uses the interior lift of a word starting in a non-marker.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("markedlift-ne-nil", "MarkedLift.ne_nil", "Both legal lifts produce a nonempty image.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("addressoccurrence", "AddressOccurrence", "An occurrence in the tail at a level whose boundary lies at the given position in the original word.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("liftpath", "LiftPath", "A finite sequence of marked lifts at the actual child choices of a fixed cut.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("centralslice", "centralSlice", "The central palindrome with the same number of letters removed from both ends.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("liftpath-centralslice", "LiftPath.centralSlice_eq", "Lifting the empty word along the cut path yields the central slice at the final offset.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("exists-liftpath-from-empty", "exists_liftPath_from_empty", "A first-child step lifts the empty word to a palindrome, which can be lifted down the actual cut path.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("centralslice-at-first-child", "centralSlice_at_first_child", "A first-child step produces a nonempty palindrome at the cut. With offset r its length is the central length minus twice r, and its complete start set is the level boundaries translated by r. Its least start is r.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("centralslice-at-leastlevel-succ", "centralSlice_at_leastLevel_succ", "Let k be the least directive level whose weight exceeds the cut. The cut is the least start of the slice from the central word at level k+1. This supplies a nonempty palindrome new at the cut.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("cut-letter-of-all-subtractions", "cut_letter_of_all_subtractions", "If every lower step takes the second child, the letter at the cut is the directive letter at the least level.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string prose,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration[(declaration.LastIndexOf('.') + 1)..]), H(declaration),
            StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(prose))), role);
}
