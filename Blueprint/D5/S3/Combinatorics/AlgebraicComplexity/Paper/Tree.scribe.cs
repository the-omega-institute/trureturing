using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class TreeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Thin tree decomposition", H("Thin tree decomposition"),
        Blocks(
            Paragraph(Text("Assemble the tower estimates into the tree decomposition of the network value.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Tree.thm_tree"),
                H("thm_tree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Theorem thm:tree.** \"There is a constant C with the following property. Let M ≥ 2, let ℓ, N ≥ 1, and let a network over an A-algebra have at most M nodes, no unit from a node to itself, and at most N units at each node. Its value is the sum, over a set of choices o (sequences of good outcomes), of values of networks with the following properties. Put Λ = (lg M)^C, where lg M = ⌊log M⌋+1, and γ = 1/log b. (a) The nodes form a rooted tree of depth at most Λ, by stages: the given nodes are of stage 0, every node but the root has its parent in the next stage and at most b children, and the root has at most C. (b) A set of at most M^C dead units may join any two nodes. All others join a node and its parent; their number is at most ΛM^(1−γ)(N+M²) for one node, its children included, and ΛM(N+M²) in all. (c) The table of a node is the given one (or 1) times the tables of the moves at it, summed over the units that they have used up. At stage 0 these are tests only; elsewhere they are tests and table entries of laws, and the numbers of layers of the law moves at a node add up to at most the number of bits of all units that it ever holds. (d) The parents, the units present, the units and numbers of the moves, and which outcomes are good are computed from o and the given numbers of units by a straight-line program with at most (MN)^C steps on numbers below (MN)^C. A step is an input, a constant, or an arbitrary function of two earlier results, given by its table (a binary operation). The program does not depend on the numbers of units, the outcomes or the tables.\" The tests are relays, and the laws are the fixed list, mapped to R. A move of num units uses num·ℓ layers, so (c) is stated as num summed over the law moves at a node against the units ever seen at it (seenAt). Units from a node to itself are also allowed: they stay, and their node sums over them (the printed formula is the case without them, cutUnits_id_cur). The operations of (d) are those of a straight-line program that may depend on M, N and ℓ.")))))));
}
