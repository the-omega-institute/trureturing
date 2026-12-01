using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CompleteSets;

internal sealed class AgamaOddPrimePrefixDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first 93 odd primes refute both source versions of Agama's Conjecture 3.1.",
        H("A counterexample to both versions of Agama's Conjecture 3.1"),
        Blocks(
            Describe.Lean(DescribeId.Create("agama-odd-prime-prefix-claim"),
                DeclarationHandle.Create(Gid + ".claim"), H("arXiv statement"),
                StatementSource.FromAuthor(Disp(Equal(F.Id("claim"),
                    Seq(Open, Trichotomy(Call("omega", F.Id("L"))), Close)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The family P consists of sets H of an odd number of "
                    + "successive odd primes starting at 3. Write L for the sum of H. Completeness "
                    + "means that L divides the product of H in the integers. In both arXiv "
                    + "versions, the count ω(L) includes each distinct prime divisor once. "
                    + "[arXiv v1, p. 5](https://arxiv.org/pdf/1802.05124v1#page=5) · "
                    + "[arXiv v2, p. 5](https://arxiv.org/pdf/1802.05124v2#page=5)"))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("agama-odd-prime-prefix-journal-claim"),
                DeclarationHandle.Create(Gid + ".journalClaim"), H("Journal statement"),
                StatementSource.FromAuthor(Disp(Equal(F.Id("journalClaim"),
                    Seq(Open, Trichotomy(Call("Omega", F.Id("L"))), Close)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The family P, sum L and integer completeness are as above. "
                    + "The printed index p∥L makes Ω(L) count the primes p that divide L and whose "
                    + "squares do not divide L. "
                    + "[Journal Definition 3.1, p. 818](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=2) · "
                    + "[Journal Conjecture 3.1, p. 822](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=6)"))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("agama-odd-prime-prefix-either-claim"),
                DeclarationHandle.Create(Gid + ".eitherClaim"), H("Disjunction of the source statements"),
                StatementSource.FromAuthor(Disp(Equal(F.Id("eitherClaim"), Seq(Open,
                    F.Id("claim"), Sp, Lor, Sp, F.Id("journalClaim"), Close)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two trichotomies are versions of the same source conjecture."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("agama-odd-prime-prefix-refutation"),
                DeclarationHandle.Create(Gid + ".result"), H("The first 93 odd primes"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("eitherClaim")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The odd primes through 491 form a strictly increasing list of "
                    + "length 93. Their sum is 21035 = 5 × 7 × 601. Each of its three prime divisors "
                    + "has exponent one. The product has no factor 601 because every entry is "
                    + "smaller than 601. The sum is composite, both counts are three, and completeness fails.")),
                    Paragraph(Text("The earlier 37-prime arXiv witness has sum 2745 = 3² × 5 × 61. "
                    + "It satisfies the journal's third alternative because 5 and 61 each have "
                    + "exponent one. "
                    + "[Earlier witness and source comparison](https://github.com/the-omega-institute/trureturing/issues/37666#issuecomment-7314898029) · "
                    + "[OEIS A071148](https://oeis.org/A071148)"))),
                DescribeRole.Theorem))));

    private static Formula Trichotomy(Formula factorCount) =>
        Seq(Forall, Sp, F.Id("H"), Sp, InMacro, Sp, F.Id("P"), Comma, Sp,
            Call("Complete", F.Id("H")), Sp, Lor, Sp, Call("Prime", F.Id("L")), Sp, Lor, Sp,
            Equal(factorCount, D(2)));
}
