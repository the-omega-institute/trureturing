using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class CayleyGapSpectrumDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum";
    private static readonly LibraryNoteRef Binomial =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/sanna2016lucasvaluation");
    private static readonly LibraryNoteRef Valuation =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/murrusanna2018kregularity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp uniform divisibility threshold for the normalized Cayley binomial coordinates.",
        H("Cayley valuation and trace-square coordinates"),
        Blocks(
            Describe.Lean(DescribeId.Create("cayley-gap-valuations"),
                DeclarationHandle.Create(Gid + ".uniform_normalized_threshold"),
                H("Uniform divisibility in the normalized p-fold step"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Binomial, Valuation),
                Blocks(
                    Paragraph(Text("Let p be prime with p ≥ 3 and p dividing the integer coefficient α. Write E for the even p-fold binomial sum and xO for the odd sum with its factor of x restored. For every integer x and y and natural n satisfying yE ≡ xO modulo p^(n+1), the equivalence p^(n+1) ∣ y ↔ p^n ∣ x holds uniformly exactly when p ≥ 5 or when p = 3 and α = 3η with η ≢ 2 modulo 3.")),
                    Paragraph(Text("The term j = 0 makes E a unit at each p-power precision. The odd sum contributes p at j = 1 and α^((p−1)/2)x^(p−1) at j = p. Every interior odd term is divisible by p², using one p from the binomial coefficient and one from α. For p ≥ 5 the last term is also divisible by p². Cancellation of p and the remaining unit gives the threshold. The p-fold statement uses the registered odd-prime scope. For α = 1 and x = 1 the odd and even sums both equal 2^(p−1), and y = 1 at n = 0 shows why coefficient divisibility matters.")),
                    Paragraph(Text("At p = 3 the exact sums are O = 3 + αx² and E = 1 + 3αx². With α = 3η the pointwise threshold becomes 3^(n+1) ∣ y ↔ 3^n ∣ x(1+ηx²). The quotient 1+ηx² is a unit for η ≡ 0 or 1 modulo 3, and for 3 dividing x in any class. At η ≡ 2, take x = 1, y = 0 and n = 1. The normalization holds modulo 9 and 9 divides y while 3 does not divide x. For α = −3, O vanishes at x = 1 and the same failure holds at every n ≥ 1. At n = 0 and at x = 0 the original threshold holds in all coefficient classes. The original sufficient condition p ≥ 5 or p² ∣ α is included.")),
                    Paragraph(Text("For the literature comparison, O is the fundamental Lucas term Uₚ with P = 2, Q = 1−αx² and discriminant 4αx², via the binomial expansion of (1±t)^p with t² = αx². At t = 0 the polynomial gives O = p. Sanna gives the binomial formula and the ramified valuation-one calculation for coprime nondegenerate sequences. Murru and Sanna give the ramified rank and valuation formula for nondegenerate sequences with p ∤ Q. The exact normalized integer telescope and the uniform cubic boundary are repository derivations."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Modular second chart and doubled trace"), Blocks(
                Paragraph(Text("For integer p dividing α, write D(s) = 1−αs². Both D(x) and D(y) are coprime to p. Under zD(x) ≡ 2x and wD(y) ≡ 2y modulo p^n, cross multiplication gives (z−w)D(x)D(y) ≡ (x−y)·2(1+αxy). If p is coprime to 2, all the indicated factors are units at precision p^n, so p^n ∣ z−w iff p^n ∣ x−y. The proof works for signed inputs and arbitrary natural n.")),
                Paragraph(Text("For the trace assume p divides α, zD(x) ≡ 2x modulo p^n and g D(x)² ≡ 2((1+αx²)²+α(2x)²−D(x)²) modulo p^n. The polynomial on the right equals 4α(2x)² in any commutative ring. Square the normalized chart congruence and cancel D(x)² to obtain g ≡ 4αz². The trace cancellation requires only the denominator unit. The repository's norm-one Lucas doubling identity gives the abstract companion-square relation for two roots with product one.")))),
            new DocumentBlock.Section(H("Controlled carrier and reported replay"), Blocks(
                Paragraph(Text("The written carrier has width two, a marked primitive even generator, odd p, precision p^S and α = p^aη ≠ 0 with η a unit. In the range 0 ≤ a < S the proposed orbit indexing uses z modulo p^(S−a). It requires both that an actual orbit representative maps to its normalized z and that every such z is represented with the asserted orbit multiplicity. Conditional on that indexing, the unlabelled square multiset is 4αz². It has p^floor((S−a)/2) zeros. A nonzero value at valuation a+2b in unit square class η has 2p^b preimages. This recovers the least valuation a and the unit square class. The written labelled adjacent-gap readout retains the finer coefficient. If a ≥ S, the displayed square values are all zero and actual orbit multiplicity still requires its own accounting.")),
                Paragraph(Text("At p = 7, the two original 15-versus-1 rotation-stable subgroup controls were reported with identical joint rotation/reflection counts. Their normalized square readouts use η represented by 1 and 3 and give disjoint nonzero sets {1,2,4} and {3,5,6}. Each nonzero value occurs twice and zero occurs once as z ranges modulo 7. The subgroup counts and identification with the chart orbit are author-reported.")),
                Paragraph(Text("The original CayleyGapSpectrum source is by Wenlin Zhang (AlyciaBHZ), commit 976a8464e45e0001d09b0838b7699cdc1ce8af82 in PR #41671 at head 4fb2451b87b47e5b1d0363d7f9f970359773bbf9. The author credits Alexa for Lean and replay and a background derivation for the starting square-multiset reduction. The historical replay in issue #39202, comment 7508580087, reports 1,539 controlled carriers and 485,369 literal powers, including 121 square-side cubic carriers and 121 excluded carriers with some agreement at the shallow N = 1 cutoff.")),
                Paragraph(Text("The actual global orbit permutation, finite indexing and surjectivity, assembly of orbit multiplicities and the labelled coefficient readout on the physical grouping remain open in the formal development. The paired-ideal Chebotarev identification remains a separate arithmetic obligation. Evaluation or exclusion of a Wall–Sun–Sun prime remains open.")))))));
}
