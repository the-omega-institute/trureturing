using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Representability;

internal sealed class MoralesRankThreeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree";
    private const string Coordinate = "D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate";
    private const string Bridge = "D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nineteen-element orientable rank-three matroid is representable in characteristic 103 and excludes characteristic zero.",
        H("An affirmative rank-three answer to Morales Question 5.1"),
        Blocks(
            Node("columns", "Integer columns",
                "The nineteen integer columns are the representatives of the projective construction in zero-based order.",
                DescribeRole.Definition),
            Node("chi", "Modified determinant signs",
                "For an ordered triple of point indices, take the sign of its integer determinant, setting every "
                + "permutation of (13,15,18) to zero.", DescribeRole.Definition),
            Node("supportCertificate", "Finite support comparison",
                "Every increasing triple has matching zero tests for the determinant modulo 103 and the modified sign."),
            Node("fieldDet_eq_zero_iff_chi", "Exact ordered-triple support",
                "For every ordered triple, its determinant over ZMod 103 vanishes exactly when its modified sign vanishes. "
                + "Alternation and repeated-index identities extend the increasing-triple check to every triple."),
            Node("chi_GPValues", "Three-term Grassmann–Plücker relations",
                "For all five indices a,b,c,d,e, the terms chi(a,b,c)chi(a,d,e), −chi(a,b,d)chi(a,c,e), "
                + "and chi(a,b,e)chi(a,c,d) are all zero or contain both 1 and −1. The determinant identity "
                + "handles unaffected relations. For an affected relation, permute the four indices so that the "
                + "first factor uses the exceptional triple. If either remaining index lies in the exceptional triple, "
                + "all three products vanish. If both lie outside it, the three pivot sign checks force the other "
                + "two terms to have opposite strict signs. The swaps preserve the sign condition, including repeated indices."),
            Node("matroid", "The matroid of the field columns",
                "The full finite index type Fin 19 carries the column matroid of the integer columns reduced over ZMod 103.",
                DescribeRole.Definition),
            Node("matroid_indep_iff", "Independence on every subset",
                "For every subset I of Fin 19, independence in the matroid is equivalent to linear independence "
                + "of the field columns on I."),
            Node("matroid_rank", "Rank three",
                "The coordinate axes form an independent triple, and any independent set in the three-dimensional ambient space has at most three elements."),
            Node("chi_ne_zero_iff_ordered_base", "Ordered bases",
                "For every triple, its sign is nonzero exactly when the ordered triple is injective and its range is a matroid basis. "
                + "Since the matroid has rank three, every basis contains exactly three elements. Enumerating those elements "
                + "as an injective triple gives a nonzero sign, so every basis occurs in the support."),
            Node("IsRankThreeChirotope", "Morales Definition 2.2 in rank three",
                "A function s from ordered triples to integers takes values in {−1,0,1}, is nonzero somewhere, "
                + "and is negated by either adjacent swap. Its nonzero values are exactly the injective ordered triples "
                + "whose ranges are bases of M. For every pivot and every four further indices, its three products "
                + "s(a,b,c)s(a,d,e), −s(a,b,d)s(a,c,e), and s(a,b,e)s(a,c,d) are all zero or contain both −1 and 1.",
                DescribeRole.Definition),
            Node("chi_chirotope", "The modified sign is a chirotope",
                "The sign range, nonzero value on (0,1,2), both adjacent swaps, ordered-basis support and all three-term sign relations hold on the same matroid."),
            Describe.Lean(DescribeId.Create("rank-three-morales-answer"),
                DeclarationHandle.Create(Module + ".exists_rank_three_orientable_only_char_103"),
                H("An orientable rank-three matroid requiring characteristic 103"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/morales2026orientablematroids")),
                Blocks(
                    Paragraph(Text("There exists a matroid M on Fin 19 with ground equal to the whole type and extended rank 3. "
                        + "There exists a sign function on its ordered triples satisfying every clause of "),
                        Ref(Module + ".IsRankThreeChirotope"), Text(".")),
                    Paragraph(Text("The very same M has a representation by nineteen vectors of ZMod 103³ as in "),
                        Ref(Bridge + ".Represents"), Text(". Both constructions use "), Ref(Coordinate + ".integerPoint"),
                        Text(" as their integer coordinates. Their reduction modulo 103 represents M, "
                        + "so both arguments use the same independence relation on every subset of Fin 19.")),
                    Paragraph(Text("For every field K and every K-module V on an additive commutative group, every "
                        + "family w from Fin 19 to V representing M forces ringChar K = 103, by "),
                        Ref(Coordinate + ".ringChar_eq_103_of_same_independence"), Text(".")),
                    Paragraph(Text("This answers the second sentence of Santiago Morales, Orientable matroids representable "
                        + "only in characteristic p, Question 5.1 (https://arxiv.org/html/2612.14131v1#S5.Thmtheorem1). "
                        + "The chirotope uses Definition 2.2 (https://arxiv.org/html/2612.14131v1#S2.Thmtheorem2). "
                        + "This nineteen-element construction gives an affirmative answer and an upper bound on rank-three ground size. "
                        + "The unrestricted minimum in the first sentence and rank-three optimality remain open."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("morales-2026-rank-three-orientable-matroid"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string name, string title, string prose, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
