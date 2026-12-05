using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Episturmian;

internal sealed class PalindromicOccurrenceLiftsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Episturmian/PalindromicOccurrenceLifts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Palindromic occurrence lifts", H("Palindromic occurrence lifts"),
        Blocks(
            Node("occurrence", "Occurrence", "The finite list of letters beginning at the given position and of the pattern length equals the pattern.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("markedstart", "markedStart", "The start of a source letter is the total length of all elementary images preceding it.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("interiorlift", "interiorLift", "Delete the first and last marker from the boundary lift Hword.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("boundary-occurrence-map", "boundary_occurrence_map", "Every occurrence of Hword starts at the image boundary of an occurrence of the original pattern. The empty source pattern is allowed.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("interior-palindrome-iff", "interior_palindrome_iff", "For a word starting with a non-marker, the trimmed lift is palindromic exactly when the source word is palindromic.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("interior-occurrence-map", "interior_occurrence_map", "Every occurrence of the trimmed palindrome starts one position after the boundary of an occurrence of its source word. The boundary lies in the same elementary image as the initial non-marker.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("boundary-strict-prefix", "boundary_strict_prefix", "The boundary lift preserves proper prefix order and strictly increases lengths between unequal nested inputs.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("interior-strict-prefix", "interior_strict_prefix", "The interior lift preserves proper prefix order for inputs beginning with the same non-marker.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("palindrome-occurrence-descent", "palindrome_occurrence_descent", "A palindrome beginning in the marker decodes from a boundary to a palindrome that can be empty. A palindrome beginning in a non-marker decodes from the interior to a nonempty palindrome with that initial letter.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("tailword", "tailWord", "The standard word of the directive beginning at the given level.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("address", "address", "The boundary of a level image in original-word coordinates.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("address-occurrence-step", "address_occurrence_step", "The boundary and interior lifts carry starts by zero and the first child weight in original-word coordinates, respectively.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("address-child-at-cut", "address_child_at_cut", "The first child is selected exactly when the parent offset is below its weight. The other branch subtracts that weight and uses the parent letter.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("extendedmu-boundary-step", "extendedMu_boundary_step", "Extending an elementary boundary lift to the original word adds the next marker image in the prescribed conjugate position.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("extendedmu-interior-trim", "extendedMu_interior_trim", "Extending a non-marker interior lift trims one first-child image length from each end of the expanded palindrome.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string prose,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration[(declaration.LastIndexOf('.') + 1)..]), H(declaration),
            StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(prose))), role);
}
