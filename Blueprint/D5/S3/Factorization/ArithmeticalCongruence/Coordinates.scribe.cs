using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.ArithmeticalCongruence;

internal sealed class CoordinatesDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Factorization/ArithmeticalCongruence/Coordinates.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/chapman2024plengths");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bounded prime coordinate controls atom counts, and entire grids of atoms occur in single powers.",
        H("Prime Coordinates in Singular Arithmetical Congruence Monoids"),
        Blocks(
            Paragraph(Text(
                "For positive integers a and b with a² ≡ a (mod b), the monoid M(a,b) consists of "
                + "1 and the integers y > 1 with y ≡ a (mod b). Write d = gcd(a,b) and c = b/d. "
                + "Singularity means d > 1. The congruence condition is independent of the positive "
                + "representative chosen for a. The complementary modulus c may be 1.")),
            DescribeNode("Nonunit", "nonunit", "Nonunits", DescribeRole.Definition,
                "A natural y is a nonunit exactly when y > 1 and y ≡ a (mod b)."),
            DescribeNode("Atom", "atom", "Atoms", DescribeRole.Definition,
                "A nonunit u is an atom if there are no nonunits y and z in the same monoid with u = yz."),
            DescribeNode("singular_split", "singular-split", "The two coprime modulus factors",
                DescribeRole.Lemma,
                "For positive a and b and an idempotent residue a modulo b, d and c are coprime "
                + "and a ≡ 1 (mod c)."),
            DescribeNode("nonunit_iff", "nonunit-iff", "Membership in congruence coordinates",
                DescribeRole.Lemma,
                "When d > 1, the original nonunit predicate is equivalent to y > 0, d dividing y, "
                + "and y ≡ 1 (mod c). This is the membership criterion in Baginski, Chapman, and "
                + "Schaeffer, Theorem 2.1. It also transfers the definition of atom to these coordinates."),
            DescribeNode("nonunit_of_mul", "nonunit-of-mul", "The nonunit cofactor criterion",
                DescribeRole.Lemma,
                "If y and yz are nonunits and d divides z, then z is a nonunit. The residue of y is "
                + "one modulo c, so yz and z have the same residue there. This is the quotient principle "
                + "used in Baginski, Chapman, and Schaeffer, Corollary 2.2."),
            DescribeNode("supported_prime_period", "supported-prime-period", "One period for all supported primes",
                DescribeRole.Lemma,
                "For a fixed nonunit x, every prime of d divides x. Every prime p dividing x is "
                + "coprime to c, so p raised to the positive period L = φ(c) is one modulo c."),
            DescribeNode("atom_bounded_coordinate", "atom-bounded-coordinate", "A required coordinate stays bounded",
                DescribeRole.Lemma,
                "For every atom u and every positive period L satisfying dᴸ ≡ 1 (mod c), some prime p "
                + "of d satisfies vₚ(u) < (L + 1)vₚ(d). If all required valuations met those thresholds, "
                + "dᴸ could be extracted with a cofactor still divisible by d and congruent to one modulo c. "
                + "This would split u into two nonunits of the original monoid."),
            DescribeNode("card_supported_atoms_le", "card-supported-atoms-le", "Counting atoms in the bounded coordinates",
                DescribeRole.Theorem,
                "Let r count the distinct primes of x and use L = φ(c). For every natural T, any finite set "
                + "of atoms supported on the primes of x whose total prime multiplicity is at most T has "
                + "cardinality at most (T + 1) to the power r − 1 times the sum of (L + 1)vₚ(d) over "
                + "the primes p of d. For each possible bounded coordinate p, its allowed valuation and "
                + "the r − 1 remaining valuations determine the atom. The estimate sums these bounds "
                + "over the required primes and allows overlaps."),
            DescribeNode("simultaneous_atom_grid", "simultaneous-atom-grid", "A whole grid in one power",
                DescribeRole.Theorem,
                "Suppose d > 1, x > 1, d divides x, x ≡ 1 (mod c), and L > 0 is a common period of "
                + "the primes of x modulo c. With r the number of those primes, there is D > 0 such that "
                + "for all n and positive T with D Tʳ ≤ n, a set of T to the power r − 1 distinct atoms "
                + "has product which, multiplied by one nonunit z, equals xⁿ. Here the nonunits are the "
                + "integers above one divisible by d and congruent to one modulo c. The proof minimizes "
                + "one required valuation among supported nonunits, then shifts every other coordinate "
                + "independently in steps of L. The fixed positive minimum prevents splitting, and the "
                + "valuations distinguish the shifts. The product budget reserves d for z and preserves "
                + "its residue. Factoring z therefore realizes all grid atoms together in the original "
                + "monoid. The grid has one atom when r = 1."),
            DescribeNode("support_power_bounds_of_grid", "support-power-bounds-of-grid",
                "From grid size and prime budget to the power bounds", DescribeRole.Lemma,
                "For positive r and D, suppose K(n) is at least T to the power r − 1 whenever T > 0 "
                + "and D Tʳ ≤ n. Suppose also that for every n and T there is a heavy count H with "
                + "K(n) ≤ C times (T + 1) to the power r − 1 plus H and TH ≤ nW. Then positive "
                + "C₁, C₂ and N give n to the power r − 1 ≤ C₁ K(n)ʳ and K(n)ʳ ≤ C₂ times n to the "
                + "power r − 1 for every n ≥ N. For r > 1 the proof takes the largest feasible grid "
                + "width. For r = 1 it chooses a threshold above the whole prime budget to obtain a "
                + "constant upper bound."),
            Paragraph(Text(
                "For a fixed nonunit x in a singular monoid, card_supported_atoms_le bounds the "
                + "number of distinct atoms in a factorization of xⁿ whose total prime multiplicity "
                + "is at most T. Each such atom divides xⁿ, so its prime divisors lie among those of x. "
                + "For the lower estimate, supported_prime_period supplies L = φ(c) for "
                + "simultaneous_atom_grid, which places a whole grid in xⁿ when T > 0 and D Tʳ ≤ n. "
                + "The criterion nonunit_iff identifies the grid atoms and the nonunit cofactor in the "
                + "original monoid. Factoring the cofactor then gives a factorization containing the whole grid.")))));

    private static DocumentBlock DescribeNode(
        string name, string id, string title, DescribeRole role, string prose) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Root + name), H(title),
            StatementSource.WithoutFormula(),
            name == "simultaneous_atom_grid" ? AssessedProvenance.FromRepo(Source) : AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
