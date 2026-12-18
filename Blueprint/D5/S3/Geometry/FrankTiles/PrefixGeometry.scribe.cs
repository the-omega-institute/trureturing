using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class PrefixGeometryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/PrefixGeometry";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lattice spacing and uniform counts of prefix images entering a real interval.",
        H("Uniform multiplicity of real prefix images"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prefix"),
                DeclarationHandle.Create(Module + ".Prefix"),
                H("Chronological pairs of words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A prefix of length n consists of two digit words of that length, the first for the point x and the second for x-s."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prefix-value"),
                DeclarationHandle.Create(Module + ".prefixValue"),
                H("Most-significant-first integer value"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Reverse the chronological word before applying wordValue. Its integer value P(w) is the sum of digitValue(k,w_i)·3^(n-1-i)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prefix-end"),
                DeclarationHandle.Create(Module + ".prefixEnd"),
                H("Terminal signed displacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a pair p=(u,v), the terminal displacement is 3^n s + P(v)-P(u)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prefix-end-zero"),
                DeclarationHandle.Create(Module + ".prefixEnd_zero"),
                H("Empty prefix state"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The terminal displacement for an empty pair is s."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prefix-end-succ"),
                DeclarationHandle.Create(Module + ".prefixEnd_succ"),
                H("Recursion on the chronological head"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a nonempty prefix, apply the signed step 3s+b-a from its two first digits a,b, then use the two remaining tails."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prefix-value-end-injective"),
                DeclarationHandle.Create(Module + ".prefixValue_end_injective"),
                H("Translate and terminal state determine labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For fixed k,s,n the map from a prefix (u,v) to (P(u),prefixEnd(k,s,(u,v))) is injective. The terminal displacement determines P(v) from P(u). Residue injectivity modulo 3^n then recovers both words."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prefix-image"),
                DeclarationHandle.Create(Module + ".prefixImage"),
                H("Actual scaled overlap image"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For p=(u,v) with final state t, the image consists of (P(u)+z)/3^n where z is in O_t."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prefix-image-zero"),
                DeclarationHandle.Create(Module + ".prefixImage_zero"),
                H("Empty-prefix image"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The affine image for the empty pair is the initial overlap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prefix-image-succ"),
                DeclarationHandle.Create(Module + ".prefixImage_succ"),
                H("Signed cylinder recursion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A nonempty prefix image factors into its first affine contraction composed with the prefix image of the two tails from the updated state."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prefix-image-subset-overlap"),
                DeclarationHandle.Create(Module + ".prefixImage_subset_overlap"),
                H("The geometric inclusion of each cylinder"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every ordered prefix its image is a subset of the original signed overlap, by the exact forward recursion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-states"),
                DeclarationHandle.Create(Module + ".signedStates"),
                H("Finite nonzero displacement interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For integer R the state set consists of the integers between -R and R with zero removed."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mem-signed-states"),
                DeclarationHandle.Create(Module + ".mem_signedStates"),
                H("Signed-state membership"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("An integer belongs to signedStates(R) exactly when it is nonzero and lies between -R and R."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("overlap-states"),
                DeclarationHandle.Create(Module + ".overlapStates"),
                H("The actual nonzero overlaps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the signed interval at radius floor((M+1)/2), including the endpoint singleton states when M is odd."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mem-overlap-states"),
                DeclarationHandle.Create(Module + ".mem_overlapStates"),
                H("Exact overlap-state membership"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Membership is equivalent to a nonzero displacement with nonempty actual overlap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("contact-core-states"),
                DeclarationHandle.Create(Module + ".contactCoreStates"),
                H("Signed lifts of the core"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the signed interval at radius floor(M/2), omitting zero and any odd-M extreme singleton states."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("contact-core-states-card"),
                DeclarationHandle.Create(Module + ".contactCoreStates_card"),
                H("Signed-core size"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The signed core has exactly twice the folded core size."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entering-prefixes"),
                DeclarationHandle.Create(Module + ".enteringPrefixes"),
                H("Prefixes meeting a real set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Keep the labelled pairs of length n whose terminal state lies in a specified finite integer set S and whose actual affine overlap image meets a specified real set U."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mem-entering-prefixes"),
                DeclarationHandle.Create(Module + ".mem_enteringPrefixes"),
                H("Membership in the entering-prefix set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A prefix belongs exactly when its terminal state lies in S and the intersection of its actual prefix image with U is nonempty."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entering-prefixes-card-le"),
                DeclarationHandle.Create(Module + ".enteringPrefixes_card_le"),
                H("Uniform Euclidean prefix count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any k,s,n and finite signed state set S, if all pairs of points of U are at distance at most 3^(-n), the number of entering labelled prefixes is at most (floor(1+diam K_k)+1)·|S|. The bound is independent of n for fixed k and S.")),
                    Paragraph(Text("Two first-word lattice translates with images meeting U differ by at most 1+diam K_k in integer coordinates. Their possible integer values therefore number at most floor(1+diam K_k)+1. Each such value together with a terminal state determines both ordered words by prefixValue_end_injective. This counts labelled prefixes even when their geometric images coincide."))),
                DescribeRole.Theorem))));
}
