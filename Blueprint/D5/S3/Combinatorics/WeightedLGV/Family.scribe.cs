using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.WeightedLGV;

internal sealed class FamilyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/WeightedLGV/Family.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/alexandersson2026leanlgv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The tail swap right-multiplies the endpoint permutation by a transposition. Dependent sink casts restore the entire signed path family after two swaps.",
        H("Signed Weighted LGV: Family"),
        Blocks(
            Node("weighted-lgv-family-castsinkpath", "castSinkPath", "castSinkPath", "Change only the sink label of a quiver path along an equality of designated sink indices.", DescribeRole.Definition),
            Node("weighted-lgv-family-castsinkpath-rfl", "castSinkPath rfl", "castSinkPath_rfl", "Source-equivalent theorem castSinkPath_rfl, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-castsinkpath-heq", "castSinkPath heq", "castSinkPath_heq", "Source-equivalent theorem castSinkPath_heq, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-weight-castsinkpath", "weight castSinkPath", "weight_castSinkPath", "Source-equivalent theorem weight_castSinkPath, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-vertices-castsinkpath", "vertices castSinkPath", "vertices_castSinkPath", "Source-equivalent theorem vertices_castSinkPath, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapfirstat-castsinkpaths", "swapFirstAt castSinkPaths", "swapFirstAt_castSinkPaths", "Tail swapping commutes with changing the two sink labels.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapsecondat-castsinkpaths", "swapSecondAt castSinkPaths", "swapSecondAt_castSinkPaths", "Source-equivalent theorem swapSecondAt_castSinkPaths, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapleftsinkeq", "swapLeftSinkEq", "swapLeftSinkEq", "The sink-label equality used by the left branch of a family swap.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swaprightsinkeq", "swapRightSinkEq", "swapRightSinkEq", "The sink-label equality used by the right branch of a family swap.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapothersinkeq", "swapOtherSinkEq", "swapOtherSinkEq", "Away from the swapped indices, the sink label is unchanged.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapsignedfamilyat", "swapSignedFamilyAt", "swapSignedFamilyAt", "Swap two tails in a signed path family at a specified common vertex.", DescribeRole.Definition),
            Node("weighted-lgv-family-swapsignedfamilyat-perm", "swapSignedFamilyAt perm", "swapSignedFamilyAt_perm", "Source-equivalent theorem swapSignedFamilyAt_perm, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapsignedfamilyat-path-left", "swapSignedFamilyAt path left", "swapSignedFamilyAt_path_left", "Source-equivalent theorem swapSignedFamilyAt_path_left, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapsignedfamilyat-path-right", "swapSignedFamilyAt path right", "swapSignedFamilyAt_path_right", "Source-equivalent theorem swapSignedFamilyAt_path_right, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapsignedfamilyat-path-of-ne", "swapSignedFamilyAt path of ne", "swapSignedFamilyAt_path_of_ne", "Source-equivalent theorem swapSignedFamilyAt_path_of_ne, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapsignedfamilyat-weight-left", "swapSignedFamilyAt weight left", "swapSignedFamilyAt_weight_left", "Source-equivalent theorem swapSignedFamilyAt_weight_left, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapsignedfamilyat-weight-right", "swapSignedFamilyAt weight right", "swapSignedFamilyAt_weight_right", "Source-equivalent theorem swapSignedFamilyAt_weight_right, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapsignedfamilyat-weight-of-ne", "swapSignedFamilyAt weight of ne", "swapSignedFamilyAt_weight_of_ne", "Source-equivalent theorem swapSignedFamilyAt_weight_of_ne, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-mem-swapsignedfamilyat-left", "mem swapSignedFamilyAt left", "mem_swapSignedFamilyAt_left", "Source-equivalent theorem mem_swapSignedFamilyAt_left, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-mem-swapsignedfamilyat-right", "mem swapSignedFamilyAt right", "mem_swapSignedFamilyAt_right", "Source-equivalent theorem mem_swapSignedFamilyAt_right, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapfirstat-swapsignedfamilyat", "swapFirstAt swapSignedFamilyAt", "swapFirstAt_swapSignedFamilyAt", "Swapping the two paths produced by a family tail swap restores the first path, up to its required sink-label cast.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapsecondat-swapsignedfamilyat", "swapSecondAt swapSignedFamilyAt", "swapSecondAt_swapSignedFamilyAt", "Swapping the two paths produced by a family tail swap restores the second path, up to its required sink-label cast.", DescribeRole.Theorem),
            Node("weighted-lgv-family-swapsignedfamilyat-twice", "swapSignedFamilyAt twice", "swapSignedFamilyAt_twice", "Swapping the same two family tails twice at the same vertex restores the original signed path family.", DescribeRole.Theorem),
            Node("weighted-lgv-family-vertices-swapsignedfamilyat-of-ne", "vertices swapSignedFamilyAt of ne", "vertices_swapSignedFamilyAt_of_ne", "Source-equivalent theorem vertices_swapSignedFamilyAt_of_ne, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-family-mem-original-of-mem-swapsignedfamilyat-of-rank-lt", "mem original of mem swapSignedFamilyAt of rank lt", "mem_original_of_mem_swapSignedFamilyAt_of_rank_lt", "A vertex above the swap rank in a swapped family path already belonged to the corresponding original path.", DescribeRole.Theorem),
            Node("weighted-lgv-family-mem-swapsignedfamilyat-iff-of-rank-eq", "mem swapSignedFamilyAt iff of rank eq", "mem_swapSignedFamilyAt_iff_of_rank_eq", "At the swap rank, membership in each indexed family path is unchanged.", DescribeRole.Theorem),
            Node("weighted-lgv-family-familyweight-swapsignedfamilyat", "familyWeight swapSignedFamilyAt", "familyWeight_swapSignedFamilyAt", "A family tail swap preserves its unsigned product weight.", DescribeRole.Theorem),
            Node("weighted-lgv-family-signedfamilyweight-swapsignedfamilyat", "signedFamilyWeight swapSignedFamilyAt", "signedFamilyWeight_swapSignedFamilyAt", "A family tail swap negates the signed LGV weight.", DescribeRole.Theorem),
            Node("weighted-lgv-family-not-signedvertexdisjoint-swapsignedfamilyat", "not signedVertexDisjoint swapSignedFamilyAt", "not_signedVertexDisjoint_swapSignedFamilyAt", "Swapping at a common vertex produces another intersecting family.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
