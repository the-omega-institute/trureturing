using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherRootedCycleBridgeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/archer2024pattern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rooting a single cycle at its minimum gives a unique word and reduces avoidance in every rotation to two ordinary pattern tests.",
        H("Rooted cycle words and circular 1432 avoidance"),
        Blocks(
            Node("cycle-word", "Cycle word from a chosen label", "cycleWord",
                "For a permutation of n labels numbered from zero, the entry at position i is the result of applying the permutation i times to the chosen starting label.", DescribeRole.Definition),
            Node("single-cycle", "Single-cycle condition", "IsSingleCycle",
                "For every pair of labels x and y, some iterate of x with index less than n equals y.", DescribeRole.Definition),
            Node("decreasing-avoidance", "Decreasing patterns in one-line notation", "AvoidsDecreasing",
                "There is no sequence of k strictly increasing input labels whose images under the permutation are strictly decreasing.", DescribeRole.Definition),
            Node("rotation-avoidance", "Avoiding 1432 from every root", "Avoids1432InEveryRotation",
                "For every starting label, the cycle word has no four entries in increasing position order whose relative ranks are 1, 4, 3, 2.", DescribeRole.Definition),
            Node("cyclic-avoider-count", "The cyclic avoider count", "count",
                "Count permutations of n labels that form a single cycle, avoid decreasing subsequences of length k in one-line notation, and avoid 1432 in every cycle form. Each permutation contributes once.", DescribeRole.Definition),
            Node("count-formula", "The proposed counting function", "formula",
                "The value is zero for k equal to zero or one. For k equal to two it is one when n equals one and zero otherwise. "
                + "For k equal to three, square (n minus two), add one, divide by two rounding down, and add one. "
                + "For k equal to four the value is one when n is at most two. Otherwise, multiply (n minus two) by three, add one, divide by two rounding down, and subtract that quotient from two raised to (n minus one). "
                + "For k at least five, add one to two raised to n, then subtract twice n plus the number of three-element subsets of n labels. All arithmetic is on natural numbers, with subtraction truncated at zero.", DescribeRole.Definition),
            Node("enumeration-statement", "The enumeration statement", "enumerationStatement",
                "The proposition asserts equality of the cyclic avoider count and the proposed counting function for every positive word length n and every positive decreasing-pattern length k.", DescribeRole.Definition),
            Node("cycle-word-zero", "The entry at position zero", "cycleWord_zero",
                "For a nonempty label set, the entry at position zero of the cycle word is the chosen starting label.", DescribeRole.Theorem),
            Node("cycle-word-bijective", "A single cycle lists each label once", "cycleWord_bijective",
                "The first n iterates of any starting label in a single cycle give a bijection from positions to labels. The single-cycle condition gives surjectivity between the two finite sets of the same size.", DescribeRole.Theorem),
            Node("cycle-word-equivalence", "The cycle word as a bijection", "cycleWordEquiv",
                "Package the cycle word of a single cycle from a chosen starting label as an equivalence of the position set with the label set.", DescribeRole.Definition),
            Node("cycle-word-step", "One step around the cycle", "cycleWord_step",
                "Applying the single-cycle permutation to the entry at any position yields the entry at the next cyclic position, including the step from the last position back to zero.", DescribeRole.Theorem),
            Node("cycle-word-step-mod", "Modular form of one step", "cycleWord_step_mod",
                "Applying the single-cycle permutation to the entry at position i gives the entry at the remainder of i plus one modulo n.", DescribeRole.Theorem),
            Node("cycle-word-rotate", "Rerooting as a position shift", "cycleWord_rotate",
                "In a single cycle, start at the entry in position r of the original word. The new entry at position i is the original entry at the remainder of r plus i modulo n.", DescribeRole.Theorem),
            Node("cycle-word-list-rotate", "Rerooting as a list rotation", "cycleWord_ofFn_rotate",
                "Listing the entries of a single cycle from the label in position r gives the original list rotated to start at position r.", DescribeRole.Theorem),
            Node("successor-permutation", "The successor permutation of a word", "successorOfWord",
                "A word that lists each label once determines a permutation sending each label to the next label in the word, with the final label sent to the first.", DescribeRole.Definition),
            Node("successor-single-cycle", "The successor permutation is a single cycle", "successorOfWord_isSingleCycle",
                "Cyclic shifts of the positions connect any two labels in the word, so the successor permutation satisfies the single-cycle condition.", DescribeRole.Theorem),
            Node("recover-cycle-word", "Reading back the original word", "cycleWord_successorOfWord",
                "In a nonempty word that lists each label once, iterating its successor permutation from the first label recovers the original entry at every position.", DescribeRole.Theorem),
            Node("recover-cycle-permutation", "Recovering the original permutation", "successorOfWord_cycleWordEquiv",
                "Reading cyclic successors from the word of a single cycle recovers the original permutation for any choice of starting label.", DescribeRole.Theorem),
            Node("minimum-rooted-equivalence", "The minimum-rooted word equivalence", "singleCycleEquivRootedWord",
                "For positive n, single-cycle permutations correspond bijectively to words that list every label once and begin at zero. Reading from zero and taking cyclic successors give the two inverse maps.", DescribeRole.Definition),
            Node("all-rooted-rotations", "Testing rotations of one chosen word", "avoids1432_iff_rooted_rotations",
                "For a single cycle and any chosen root, avoidance of 1432 from every starting label is equivalent to avoidance in every cyclic position shift of that root's word. Each starting label occurs at a position of the chosen word.", DescribeRole.Theorem),
            Node("decreasing-successor-edges", "Decreasing patterns as ordered successor edges", "avoidsDecreasing_successorOfWord_iff",
                "The successor permutation avoids a decreasing pattern of length k exactly when no k word positions have strictly increasing source labels and strictly decreasing cyclic successor labels, in the same chosen order.", DescribeRole.Theorem),
            Node("minimum-rooted-pattern-tests", "The 321 and 2143 tests after the root", "avoids1432_iff_minimum_rooted_avoids321_2143",
                "For a single cycle on a nonempty label set, every rotation avoids 1432 exactly when the word rooted at zero avoids both 321 and 2143 on its positive positions. "
                + "Prepending zero to a decreasing triple gives 1432, and rotating a 2143 occurrence to start at its least entry gives 1432. Conversely, the order of a rotated occurrence in the rooted word yields a decreasing triple or a 2143 occurrence after zero.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
