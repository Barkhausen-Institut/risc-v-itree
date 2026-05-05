# Simple RISC-V test program
# Tests basic arithmetic and sets a0=0 on success (PASS)
# Convention: a0=0 means PASS, a0=(test_num<<1)|1 means FAIL

.section .text
.globl _start

_start:
    # Test 1: ADD instruction
    li   t0, 5          # t0 = 5
    li   t1, 3          # t1 = 3
    add  t2, t0, t1     # t2 = t0 + t1 = 8
    li   t3, 8          # expected result
    bne  t2, t3, fail1  # if t2 != 8, fail

    # Test 2: SUB instruction
    li   t0, 10         # t0 = 10
    li   t1, 4          # t1 = 4
    sub  t2, t0, t1     # t2 = t0 - t1 = 6
    li   t3, 6          # expected result
    bne  t2, t3, fail2  # if t2 != 6, fail

    # Test 3: AND instruction
    li   t0, 0xFF       # t0 = 0xFF
    li   t1, 0x0F       # t1 = 0x0F
    and  t2, t0, t1     # t2 = t0 & t1 = 0x0F
    li   t3, 0x0F       # expected result
    bne  t2, t3, fail3  # if t2 != 0x0F, fail

    # All tests passed
    li   a0, 0          # a0 = 0 means PASS
    j    halt

fail1:
    li   a0, 3          # (1 << 1) | 1 = 3
    j    halt

fail2:
    li   a0, 5          # (2 << 1) | 1 = 5
    j    halt

fail3:
    li   a0, 7          # (3 << 1) | 1 = 7
    j    halt

halt:
    # Infinite loop (or ecall to exit)
    ecall
    j    halt
