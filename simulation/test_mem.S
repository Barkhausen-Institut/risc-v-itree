# Simple memory read/write test
# Writes a value to memory, reads it back, and verifies

.section .text
.globl _start

_start:
    # Test 1: Store word and load word
    li      t0, 0x12345678      # Value to store
    la      t1, test_data       # Address to store at
    sw      t0, 0(t1)           # Store word
    lw      t2, 0(t1)           # Load word back
    bne     t0, t2, fail        # Compare - fail if not equal

    # Test 2: Store byte and load byte
    li      t0, 0xAB            # Value to store (byte)
    sb      t0, 4(t1)           # Store byte at offset 4
    lbu     t2, 4(t1)           # Load unsigned byte back
    bne     t0, t2, fail        # Compare

    # Test 3: Store halfword and load halfword
    li      t0, 0xBEEF          # Value to store (halfword)
    sh      t0, 8(t1)           # Store halfword at offset 8
    lhu     t2, 8(t1)           # Load unsigned halfword back
    bne     t0, t2, fail        # Compare

    # Test 4: Signed load test
    li      t0, 0xFF            # Store 0xFF (will be -1 when sign extended)
    sb      t0, 12(t1)          # Store byte
    lb      t2, 12(t1)          # Load signed byte (should be -1 = 0xFFFFFFFF)
    li      t3, -1              # Expected value
    bne     t2, t3, fail        # Compare

    # All tests passed
pass:
    li      gp, 1               # gp = 1 means PASS
    li      a0, 0               # a0 = 0 means PASS
    j       done

fail:
    li      gp, 2               # gp != 1 means FAIL
    li      a0, 1               # a0 != 0 means FAIL

done:
    # Infinite loop (halt)
    j       done

.section .data
.align 4
test_data:
    .word 0                     # Space for test data
    .word 0
    .word 0
    .word 0
