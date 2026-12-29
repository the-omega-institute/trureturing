using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics;

internal sealed class UlamAnticodeFiveCertificateDocument : IScribeDocumentDefinition
{
    private const string WordModel = "D5/S0/Certificates/Combinatorics/UlamAnticodeFive";
    private const string Prefix = "D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A kernel-checked include/exclude search covers large anchored cliques outside the ten ordered-triple cylinders.",
        H("The finite search certificate"),
        Blocks(
            Paragraph(Text(
                "The graph has one vertex for each of the 120 lexicographic ranks of five-letter "
                + "permutation words. Rank zero is the identity. Two distinct ranks are adjacent "
                + "when their words share a subsequence of length three, so the cliques encode "
                + "families of Ulam diameter at most two.")),
            Describe.Lean(
                DescribeId.Create("ulam-five-common-subsequence-iff"),
                DeclarationHandle.Create(Prefix + "common_iff_hasCommonSubsequence"),
                H("Subsequences and the lists used to test them"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any two words and any length k, a length-k sublist common to both "
                    + "words exists exactly when their lists of length-k sublists have a "
                    + "common entry. This identifies the permutation model's common-subsequence "
                    + "condition with the word model's."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ulam-five-shared-iff"),
                DeclarationHandle.Create(Prefix + "shared_iff"),
                H("The subsequence test"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any two words and any length k, testing whether a length-k sublist "
                    + "of the first occurs among the length-k sublists of the second returns true "
                    + "exactly when they share an ordered subsequence of that length. The search "
                    + "uses length three to join distinct ranks and length four to test ball membership."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ulam-five-cylinders"),
                DeclarationHandle.Create(Prefix + "cylinders"),
                H("The ten cylinders through the identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Number the five symbols from one to five for the decimal codes. The ten "
                    + "length-three subsequences of the identity are 123, 124, 125, 134, 135, "
                    + "145, 234, 235, 245, and 345. For each code, the corresponding cylinder "
                    + "consists of the ranks whose words contain that triple. A cylinder can "
                    + "contain a family through the identity only if its triple occurs in the identity."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-clique"),
                DeclarationHandle.Create(Prefix + "Clique"),
                H("Cliques for the Boolean adjacency relation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Boolean adjacency test must return true on every ordered pair of distinct vertices in the clique."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-certificate-tree"),
                DeclarationHandle.Create(Prefix + "Certificate"),
                H("The finite certificate tree"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every split node names a vertex and has an include subtree and an exclude "
                    + "subtree. A leaf directs the checker to test a size bound, a coloring bound, "
                    + "containment in a cylinder, or coverage by a target."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-cover"),
                DeclarationHandle.Create(Prefix + "cover"),
                H("The finite color cover"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cover is the union of the finite vertex blocks supplied by the coloring."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-independent"),
                DeclarationHandle.Create(Prefix + "independent"),
                H("Independent coloring blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("independent tests that every pair in one coloring block is equal or nonadjacent."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-certificate-check"),
                DeclarationHandle.Create(Prefix + "check"),
                H("Branching and leaf checks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At a node, R is the selected set and P is the remaining candidate set. "
                        + "A split chooses a vertex in P. The include branch adds it to R and "
                        + "keeps only the other candidates to which it is adjacent. The exclude branch "
                        + "removes it from P. The checker requires both branches to pass.")),
                    Paragraph(Text(
                        "A size leaf checks that the sum of the two set sizes is strictly below "
                        + "eighteen. A coloring leaf checks that the proposed blocks cover P and "
                        + "that each block is independent. A clique can take at most one vertex "
                        + "from each block, so the size of R plus the number of blocks must be "
                        + "strictly below eighteen. A container leaf checks that one listed container "
                        + "contains all of R and P. A covered leaf checks that one listed target "
                        + "contains all of R and P and has exactly eighteen vertices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-certificate-sound"),
                DeclarationHandle.Create(Prefix + "check_sound"),
                H("Soundness for every large completion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Suppose the checker accepts a tree at R and P for a Boolean adjacency "
                        + "relation on a type with decidable equality. Let F be a clique "
                        + "of size at least eighteen which contains R, is contained in the union "
                        + "of R and P, and is contained in none of the listed containers. Then F "
                        + "has size eighteen and is one of the listed targets.")),
                    Paragraph(Text(
                        "Follow the include or exclude branch according to whether the split "
                        + "vertex belongs to F. The clique property keeps every remaining member "
                        + "of F in the support of the include branch. The size and coloring leaves "
                        + "contradict the size of F, and a container leaf contradicts its escape "
                        + "condition. At a covered leaf, inclusion in an eighteen-vertex target "
                        + "forces equality with that target."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ulam-five-certificate-targets"),
                DeclarationHandle.Create(Prefix + "targets"),
                H("Targets generated from representative codes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each of the 27 recorded actions chooses one of three representative code "
                    + "lists, a rank encoding a symbol relabelling, and a choice of position reversal. "
                    + "Apply that action to the codes and select the ranks whose words have "
                    + "one of the resulting codes. The list of these rank sets supplies the "
                    + "targets for covered leaves."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-certificate-accepted"),
                DeclarationHandle.Create(Prefix + "accepted_eq_true"),
                H("Kernel acceptance of the fixed payload"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The acceptance flag evaluates to true in the kernel. The format checks "
                        + "verify 74 pages with at most 32 octets per page and only three in the "
                        + "final page. Decoding consumes the full stream. The checker starts "
                        + "with rank zero selected and its neighbors as candidates.")),
                    Paragraph(Text(
                        "Each of the three representative rank sets has size eighteen, contains "
                        + "rank zero, forms a clique, and has a member outside each listed "
                        + "cylinder. At each of the 120 center ranks, each set has a member "
                        + "whose word shares no subsequence of length four with the center's "
                        + "word. For every increasing pair of representative indices, the checker "
                        + "also verifies that none of the 120 relabelling ranks, with either "
                        + "reversal choice, gives equality of the two code sets."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ulam-five-certificate-anchored-coverage"),
                DeclarationHandle.Create(Prefix + "anchored_coverage"),
                H("Coverage at the anchored root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Given acceptance, take a clique of at least eighteen vertices that "
                    + "contains rank zero and is contained in none of the ten listed cylinders. "
                    + "Every other member is a neighbor of zero, so the clique fits the root "
                    + "support. Checker soundness gives size eighteen and membership in the "
                    + "target list. Radius-one checks enter acceptance through the representatives."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ulam-five-certificate-word-binding"),
                DeclarationHandle.Create(Prefix + "WordBinding"),
                H("Rank-to-permutation correspondence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "WordBinding asks for a bijection from the 120 ranks to the permutations "
                    + "of five symbols. At every rank, reading the corresponding permutation "
                    + "in position order must give the word stored at that rank."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-permutation-admissible"),
                DeclarationHandle.Create(Prefix + "Admissible"),
                H("Admissibility on permutations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Read each permutation as a word in position order. Distinct members "
                    + "must share an ordered subsequence of length three. Every word of "
                    + "length three must be omitted as a subsequence by some member. For "
                    + "each permutation center some member must share no subsequence of "
                    + "length four with that center."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ulam-five-certificate-result-type"),
                DeclarationHandle.Create(Prefix + "Result"),
                H("The permutation classification proposition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "This proposition specifies three requirements on the permutation model. "
                    + "Admissible families have size at most eighteen. Each indexed representative "
                    + "is admissible and has size eighteen. For each admissible family of size "
                    + "eighteen, there is exactly one representative index with which the family "
                    + "shares an orbit under common relabelling and optional simultaneous reversal."))),
                DescribeRole.Definition)),
        [DocumentEdge.Dependency.Create(GidRef.Create(WordModel))]));
}
